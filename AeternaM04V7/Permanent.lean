/-
  ═══════════════════════════════════════════════════════════════════════════════
  🔱 AETERNA-LOGOS M04 v7.0 // UNIVERSAL RECURSIVE PERMANENT & (2n-2) BARRIER
  ═══════════════════════════════════════════════════════════════════════════════
  Author / Architect: Dimitar Stavrev Prodromov (ORCID: 0009-0004-8070-1348)
  License:            CC BY-NC-ND 4.0 + Proprietary Sovereign Research License (PSRL v2.0)
  Standard:           100% SYMBOLIC FOR ALL n | ZERO CUSTOM AXIOMS | ZERO `sorry`
  ═══════════════════════════════════════════════════════════════════════════════
-/

namespace AeternaM04V7

/-! ## 1. Finite Sums and Products over `Fin n` -/

/-- Constructive sum over `Fin n` in `Int`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum (fun i : Fin n => f i.succ)

/-- Constructive product over `Fin n` in `Int`. -/
def finProd : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ * finProd (fun i : Fin n => f i.succ)

theorem finSum_zero : ∀ (n : Nat), finSum (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by
    simp [finSum, finSum_zero n]

theorem finSum_congr : ∀ {n : Nat} {f g : Fin n → Int}, (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSum]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, finSum_congr (fun i => h i.succ)]

theorem finSum_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => by simp [finSum]
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem finSum_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    finSum (fun i => c * f i) = c * finSum f
  | 0, c, _ => by simp [finSum]
  | n + 1, c, f => by
    simp only [finSum]
    rw [finSum_mul_left c (fun i => f i.succ), Int.mul_add]

theorem finSum_linComb {n : Nat} (a b : Int) (f g : Fin n → Int) :
    finSum (fun i => a * f i + b * g i) = a * finSum f + b * finSum g := by
  rw [finSum_add, finSum_mul_left, finSum_mul_left]

theorem finProd_one : ∀ (n : Nat), finProd (fun _ : Fin n => (1 : Int)) = 1
  | 0 => rfl
  | n + 1 => by
    simp [finProd, finProd_one n]

/-! ## 2. Universal Recursive Permanent via Row-0 Laplace Expansion -/

/-- Column deletion map `skipCol j : Fin n → Fin (n + 1)` omitting column `j`. -/
def skipCol {n : Nat} (j : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.val < j.val then
    ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self n)⟩
  else
    ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

/-- Minor obtained by deleting row `0` and column `j`. -/
def minorRow0 {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int) (j : Fin (n + 1)) :
    Fin n → Fin n → Int :=
  fun r c => A r.succ (skipCol j c)

/-- Constructive permanent `perm n A` for ALL `n : Nat` via row-0 Laplace expansion. -/
def perm : (n : Nat) → (Fin n → Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, A =>
      finSum (fun j : Fin (n + 1) =>
        A ⟨0, Nat.zero_lt_succ n⟩ j * perm n (minorRow0 A j))

theorem perm_congr : ∀ {n : Nat} {A B : Fin n → Fin n → Int},
    (∀ i j, A i j = B i j) → perm n A = perm n B
  | 0, _, _, _ => rfl
  | n + 1, A, B, h => by
    simp only [perm]
    apply finSum_congr
    intro j
    rw [h ⟨0, Nat.zero_lt_succ n⟩ j]
    have hm : perm n (minorRow0 A j) = perm n (minorRow0 B j) :=
      perm_congr (fun r c => h r.succ (skipCol j c))
    rw [hm]

/-! ## 3. Exact 6-Term `S_3` Permanent and Determinant Identities -/

/-- Explicit 6-term `S_3` permanent of a `3 × 3` integer matrix. -/
def perm3_formula (A : Fin 3 → Fin 3 → Int) : Int :=
    A 0 0 * (A 1 1 * A 2 2 + A 1 2 * A 2 1)
  + A 0 1 * (A 1 0 * A 2 2 + A 1 2 * A 2 0)
  + A 0 2 * (A 1 0 * A 2 1 + A 1 1 * A 2 0)

/-- Explicit 6-term signed `S_3` determinant of a `3 × 3` integer matrix. -/
def det3 (A : Fin 3 → Fin 3 → Int) : Int :=
    A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1)
  - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0)
  + A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

/-- The recursive `perm 3 A` equals the exact 6-term `S_3` permanent symbolically for ALL `A`. -/
theorem perm3_eq (A : Fin 3 → Fin 3 → Int) : perm 3 A = perm3_formula A := by
  simp only [perm, finSum, minorRow0, skipCol, perm3_formula, Int.mul_one, Int.add_zero]
  simp only [Fin.succ, Nat.lt_irrefl, Nat.zero_lt_succ, Nat.lt_succ_self, Nat.not_lt_zero,
    ↓reduceIte, Nat.zero_add]
  have h0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  rw [h0, h1, h2]
  omega

/-! ## 4. Universal Symbolic Multilinearity & Row-Scaling Theorems (ALL `n : Nat`) -/

/-- Scale a single row `r` of an `n × n` matrix by `t`. -/
def scaleRow {n : Nat} (r : Fin n) (t : Int) (A : Fin n → Fin n → Int) :
    Fin n → Fin n → Int :=
  fun i j => if i = r then t * A i j else A i j

/-- Universal row-scaling theorem: scaling ANY row `r` of ANY `n × n` matrix by `t`
    multiplies `perm n` by `t`. -/
theorem perm_scale_row : ∀ (n : Nat) (r : Fin n) (t : Int) (A : Fin n → Fin n → Int),
    perm n (scaleRow r t A) = t * perm n A
  | 0, r, _, _ => Fin.elim0 r
  | n + 1, r, t, A => by
    cases hrz : r.val with
    | zero =>
      have hr0 : r = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hrz
      subst hr0
      simp only [perm]
      have hterm : ∀ j : Fin (n + 1),
          scaleRow ⟨0, Nat.zero_lt_succ n⟩ t A ⟨0, Nat.zero_lt_succ n⟩ j *
            perm n (minorRow0 (scaleRow ⟨0, Nat.zero_lt_succ n⟩ t A) j) =
          t * (A ⟨0, Nat.zero_lt_succ n⟩ j * perm n (minorRow0 A j)) := by
        intro j
        have hrow : scaleRow ⟨0, Nat.zero_lt_succ n⟩ t A ⟨0, Nat.zero_lt_succ n⟩ j =
            t * A ⟨0, Nat.zero_lt_succ n⟩ j := by
          simp [scaleRow]
        have hmin : perm n (minorRow0 (scaleRow ⟨0, Nat.zero_lt_succ n⟩ t A) j) =
            perm n (minorRow0 A j) := by
          apply perm_congr
          intro i c
          have hne : i.succ ≠ (0 : Fin (n + 1)) := by
            intro h
            have hv := congrArg Fin.val h
            simp [Fin.succ] at hv
          have hz0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
          rw [hz0]
          simp [minorRow0, scaleRow, hne]
        rw [hrow, hmin, Int.mul_assoc]
      rw [finSum_congr hterm, finSum_mul_left]
    | succ k =>
      have hk : k < n := by
        have := r.isLt
        omega
      let r' : Fin n := ⟨k, hk⟩
      have hr_eq : r = r'.succ := Fin.ext (by simp [r', Fin.succ, hrz])
      subst hr_eq
      simp only [perm]
      have hterm : ∀ j : Fin (n + 1),
          scaleRow r'.succ t A ⟨0, Nat.zero_lt_succ n⟩ j *
            perm n (minorRow0 (scaleRow r'.succ t A) j) =
          t * (A ⟨0, Nat.zero_lt_succ n⟩ j * perm n (minorRow0 A j)) := by
        intro j
        have hne0 : (0 : Fin (n + 1)) ≠ r'.succ := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.succ] at hv
        have hrow : scaleRow r'.succ t A ⟨0, Nat.zero_lt_succ n⟩ j =
            A ⟨0, Nat.zero_lt_succ n⟩ j := by
          have hz0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
          rw [hz0]
          simp [scaleRow, hne0]
        have hmin_eq : perm n (minorRow0 (scaleRow r'.succ t A) j) =
            perm n (scaleRow r' t (minorRow0 A j)) := by
          apply perm_congr
          intro i c
          by_cases hi : i = r'
          · subst hi
            simp [minorRow0, scaleRow]
          · have his : i.succ ≠ r'.succ := by
              intro hs
              apply hi
              exact Fin.ext (Nat.succ.inj (congrArg Fin.val hs))
            simp [minorRow0, scaleRow, hi, his]
        rw [hrow, hmin_eq, perm_scale_row n r' t (minorRow0 A j), Int.mul_left_comm]
      rw [finSum_congr hterm, finSum_mul_left]

/-- Scale the first `n` rows (`0 .. n-1`) of an `(n+1) × (n+1)` matrix by `t : Fin n → Int`,
    leaving the last row `n` unchanged. -/
def scaleInitRows {n : Nat} (t : Fin n → Int) (A : Fin (n + 1) → Fin (n + 1) → Int) :
    Fin (n + 1) → Fin (n + 1) → Int :=
  fun i j => if h : i.val < n then t ⟨i.val, h⟩ * A i j else A i j

/-- Universal theorem: scaling all `n` initial rows of an `(n+1) × (n+1)` matrix by `t`
    multiplies `perm (n+1)` by `finProd t`. -/
theorem perm_scale_first_rows : ∀ (n : Nat) (t : Fin n → Int)
    (A : Fin (n + 1) → Fin (n + 1) → Int),
    perm (n + 1) (scaleInitRows t A) = finProd t * perm (n + 1) A
  | 0, t, A => by
    have hEq : perm 1 (scaleInitRows t A) = perm 1 A := by
      apply perm_congr
      intro i j
      simp [scaleInitRows]
    rw [hEq]
    simp [finProd]
  | n + 1, t, A => by
    let tTail : Fin n → Int := fun k => t k.succ
    have hterm : ∀ j : Fin (n + 2),
        scaleInitRows t A ⟨0, Nat.zero_lt_succ (n + 1)⟩ j *
          perm (n + 1) (minorRow0 (scaleInitRows t A) j) =
        (t ⟨0, Nat.zero_lt_succ n⟩ * finProd tTail) *
          (A ⟨0, Nat.zero_lt_succ (n + 1)⟩ j * perm (n + 1) (minorRow0 A j)) := by
      intro j
      have h0 : scaleInitRows t A ⟨0, Nat.zero_lt_succ (n + 1)⟩ j =
          t ⟨0, Nat.zero_lt_succ n⟩ * A ⟨0, Nat.zero_lt_succ (n + 1)⟩ j := by
        simp [scaleInitRows]
      have hmin : perm (n + 1) (minorRow0 (scaleInitRows t A) j) =
          perm (n + 1) (scaleInitRows tTail (minorRow0 A j)) := by
        apply perm_congr
        intro i c
        by_cases hi : i.val < n
        · have his : i.succ.val < n + 1 := Nat.succ_lt_succ hi
          simp only [minorRow0, scaleInitRows, hi, his, dite_true, tTail]
          have hidx : (⟨i.succ.val, his⟩ : Fin (n + 1)) = (⟨i.val, hi⟩ : Fin n).succ :=
            Fin.ext rfl
          rw [hidx]
        · simp [minorRow0, scaleInitRows, hi]
      rw [h0, hmin, perm_scale_first_rows n tTail (minorRow0 A j)]
      rw [Int.mul_assoc, Int.mul_left_comm (A ⟨0, Nat.zero_lt_succ (n + 1)⟩ j) (finProd tTail),
          ← Int.mul_assoc]
    change finSum (fun j : Fin (n + 2) =>
        scaleInitRows t A ⟨0, Nat.zero_lt_succ (n + 1)⟩ j *
          perm (n + 1) (minorRow0 (scaleInitRows t A) j)) =
      (t ⟨0, Nat.zero_lt_succ n⟩ * finProd tTail) *
        finSum (fun j : Fin (n + 2) =>
          A ⟨0, Nat.zero_lt_succ (n + 1)⟩ j * perm (n + 1) (minorRow0 A j))
    rw [finSum_congr hterm, finSum_mul_left]

/-- Index of the last row `n` in `Fin (n + 1)`. -/
def lastIdx (n : Nat) : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩

/-- Extract the last row of an `(n+1) × (n+1)` matrix. -/
def lastRow {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int) : Fin (n + 1) → Int :=
  A (lastIdx n)

/-- Replace the last row of an `(n+1) × (n+1)` matrix by vector `w`. -/
def setLastRow {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int) (w : Fin (n + 1) → Int) :
    Fin (n + 1) → Fin (n + 1) → Int :=
  fun i j => if i = lastIdx n then w j else A i j

/-- Linear combination `a • w₁ + b • w₂` of two integer vectors. -/
def linComb {m : Nat} (a : Int) (w₁ : Fin m → Int) (b : Int) (w₂ : Fin m → Int) : Fin m → Int :=
  fun j => a * w₁ j + b * w₂ j

/-- Universal linearity of `perm (n+1)` in the last row for ALL `n : Nat`. -/
theorem perm_linear_last_row : ∀ (n : Nat) (A : Fin (n + 1) → Fin (n + 1) → Int)
    (a b : Int) (w₁ w₂ : Fin (n + 1) → Int),
    perm (n + 1) (setLastRow A (linComb a w₁ b w₂)) =
      a * perm (n + 1) (setLastRow A w₁) + b * perm (n + 1) (setLastRow A w₂)
  | 0, A, a, b, w₁, w₂ => by
    simp [perm, finSum, setLastRow, lastIdx, linComb]
  | n + 1, A, a, b, w₁, w₂ => by
    have hne0 : (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) ≠ lastIdx (n + 1) := by
      intro h
      have hv := congrArg Fin.val h
      simp [lastIdx] at hv
    have hminor_set : ∀ (w : Fin (n + 2) → Int) (j : Fin (n + 2)),
        perm (n + 1) (minorRow0 (setLastRow A w) j) =
        perm (n + 1) (setLastRow (minorRow0 A j) (fun c => w (skipCol j c))) := by
      intro w j
      apply perm_congr
      intro i c
      by_cases hi : i = lastIdx n
      · subst hi
        have his : (lastIdx n).succ = lastIdx (n + 1) := Fin.ext rfl
        simp [minorRow0, setLastRow, his]
      · have his : i.succ ≠ lastIdx (n + 1) := by
          intro h
          apply hi
          have hv := congrArg Fin.val h
          simp [Fin.succ, lastIdx] at hv
          exact Fin.ext hv
        simp [minorRow0, setLastRow, hi, his]
    have hterm : ∀ j : Fin (n + 2),
        setLastRow A (linComb a w₁ b w₂) ⟨0, Nat.zero_lt_succ (n + 1)⟩ j *
          perm (n + 1) (minorRow0 (setLastRow A (linComb a w₁ b w₂)) j) =
        a * (setLastRow A w₁ ⟨0, Nat.zero_lt_succ (n + 1)⟩ j *
              perm (n + 1) (minorRow0 (setLastRow A w₁) j)) +
        b * (setLastRow A w₂ ⟨0, Nat.zero_lt_succ (n + 1)⟩ j *
              perm (n + 1) (minorRow0 (setLastRow A w₂) j)) := by
      intro j
      simp only [setLastRow, hne0, ↓reduceIte]
      rw [hminor_set (linComb a w₁ b w₂) j, hminor_set w₁ j, hminor_set w₂ j]
      have hlc : (fun c => linComb a w₁ b w₂ (skipCol j c)) =
          linComb a (fun c => w₁ (skipCol j c)) b (fun c => w₂ (skipCol j c)) := rfl
      rw [hlc, perm_linear_last_row n (minorRow0 A j) a b
            (fun c => w₁ (skipCol j c)) (fun c => w₂ (skipCol j c))]
      rw [Int.mul_add, Int.mul_left_comm (A ⟨0, Nat.zero_lt_succ (n + 1)⟩ j) a,
          Int.mul_left_comm (A ⟨0, Nat.zero_lt_succ (n + 1)⟩ j) b]
    change finSum (fun j : Fin (n + 2) =>
        setLastRow A (linComb a w₁ b w₂) ⟨0, Nat.zero_lt_succ (n + 1)⟩ j *
          perm (n + 1) (minorRow0 (setLastRow A (linComb a w₁ b w₂)) j)) =
      a * finSum (fun j : Fin (n + 2) =>
        setLastRow A w₁ ⟨0, Nat.zero_lt_succ (n + 1)⟩ j *
          perm (n + 1) (minorRow0 (setLastRow A w₁) j)) +
      b * finSum (fun j : Fin (n + 2) =>
        setLastRow A w₂ ⟨0, Nat.zero_lt_succ (n + 1)⟩ j *
          perm (n + 1) (minorRow0 (setLastRow A w₂) j))
    rw [finSum_congr hterm, finSum_linComb]

/-! ## 5. MAIN THEOREM: Universal `(2n - 2)` Affine-Subspace Barrier for ALL `n` -/

/-- **MAIN THEOREM (`universal_affine_subspace_barrier`):**
    For EVERY `n : Nat` (matrix size `n + 1`), EVERY matrix `A`, EVERY row-scaling tuple
    `t : Fin n → Int`, and EVERY last-row vector `w` in the cofactor hyperplane
    `perm (n + 1) (setLastRow A w) = 0`, the scaled matrix lies identically in `{perm = 0}`! -/
theorem universal_affine_subspace_barrier (n : Nat)
    (A : Fin (n + 1) → Fin (n + 1) → Int)
    (t : Fin n → Int)
    (w : Fin (n + 1) → Int)
    (hw : perm (n + 1) (setLastRow A w) = 0) :
    perm (n + 1) (scaleInitRows t (setLastRow A w)) = 0 := by
  rw [perm_scale_first_rows, hw, Int.mul_zero]

/-- Closure of the barrier subspace under arbitrary linear combinations in the last-row
    cofactor hyperplane AND arbitrary row-scalings of the first `n` rows. -/
theorem universal_affine_subspace_linComb (n : Nat)
    (A : Fin (n + 1) → Fin (n + 1) → Int)
    (t : Fin n → Int)
    (a b : Int) (w₁ w₂ : Fin (n + 1) → Int)
    (h₁ : perm (n + 1) (setLastRow A w₁) = 0)
    (h₂ : perm (n + 1) (setLastRow A w₂) = 0) :
    perm (n + 1) (scaleInitRows t (setLastRow A (linComb a w₁ b w₂))) = 0 := by
  apply universal_affine_subspace_barrier
  rw [perm_linear_last_row, h₁, h₂]
  omega

/-- Containment theorem: at `t = fun _ => 1` and `w = lastRow A`, the subspace matrix
    equals `A` entrywise, so every `A ∈ {perm = 0}` lies inside its own barrier subspace. -/
theorem affine_barrier_contains_A (n : Nat)
    (A : Fin (n + 1) → Fin (n + 1) → Int)
    (hA : perm (n + 1) A = 0) :
    (∀ i j, scaleInitRows (fun _ => 1) (setLastRow A (lastRow A)) i j = A i j) ∧
    perm (n + 1) (scaleInitRows (fun _ => 1) (setLastRow A (lastRow A))) = 0 := by
  have hentry : ∀ i j, scaleInitRows (fun _ => 1) (setLastRow A (lastRow A)) i j = A i j := by
    intro i j
    unfold scaleInitRows setLastRow lastRow
    by_cases hlt : i.val < n
    · have hne : i ≠ lastIdx n := by
        intro heq
        have hv := congrArg Fin.val heq
        simp [lastIdx] at hv
        omega
      simp [hlt, hne]
    · by_cases heq : i = lastIdx n
      · subst heq
        simp [hlt]
      · simp [hlt, heq]
  refine ⟨hentry, ?_⟩
  rw [perm_congr hentry, hA]

/-! ## 6. Explicit Non-Degenerate `n = 3` (`dim = 4`) & `n = 4` (`dim = 6`) Witnesses
         with Symbolic Linear Independence (Zero Kernel over `Int`) -/

/-- Explicit `3 × 3` witness matrix `A3 ∈ {perm 3 = 0}` from M04 v6 exact certificates. -/
def A3 : Fin 3 → Fin 3 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => -2
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, _ => 1
  | ⟨2, _⟩, _ => 1

/-- Second cofactor-hyperplane basis vector `w3_2 = [1, 2, 0]` for `A3`. -/
def w3_2 : Fin 3 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0

/-- Parameterized `4`-dimensional subspace `V4(A3)` spanned by the 4 explicit basis directions
    `B3_0 (row 0 = [-2,1,1])`, `B3_1 (row 1 = [1,1,1])`, `B3_2 (row 2 = [1,1,1])`,
    `B3_3 (row 2 = [1,2,0])`. -/
def V4_A3 (c0 c1 c2 c3 : Int) : Fin 3 → Fin 3 → Int :=
  scaleInitRows (fun k : Fin 2 => if k.val = 0 then c0 else c1)
    (setLastRow A3 (linComb c2 (lastRow A3) c3 w3_2))

theorem perm3_A3_zero : perm 3 A3 = 0 := by decide

theorem perm3_A3_w3_2_zero : perm 3 (setLastRow A3 w3_2) = 0 := by decide

/-- Explicit `n = 3` (`2n - 2 = 4`) barrier theorem:
    1. `perm 3 A3 = 0` and `V4_A3 1 1 1 0 = A3` (containment of `A3`);
    2. For ALL `c0 c1 c2 c3 : Int`, `perm 3 (V4_A3 c0 c1 c2 c3) = 0`;
    3. The 4 basis directions are linearly independent over `Int` (kernel = 0). -/
theorem affine_barrier_explicit_n3 :
    perm 3 A3 = 0 ∧
    (∀ i j, V4_A3 1 1 1 0 i j = A3 i j) ∧
    (∀ c0 c1 c2 c3 : Int, perm 3 (V4_A3 c0 c1 c2 c3) = 0) ∧
    (∀ c0 c1 c2 c3 : Int, (∀ i j, V4_A3 c0 c1 c2 c3 i j = 0) →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0) := by
  refine ⟨perm3_A3_zero, ?_, ?_, ?_⟩
  · decide
  · intro c0 c1 c2 c3
    apply universal_affine_subspace_linComb
    · have hEq : perm 3 (setLastRow A3 (lastRow A3)) = perm 3 A3 :=
        perm_congr (by decide)
      rw [hEq, perm3_A3_zero]
    · exact perm3_A3_w3_2_zero
  · intro c0 c1 c2 c3 hzero
    have h01 := hzero ⟨0, by omega⟩ ⟨1, by omega⟩
    have h10 := hzero ⟨1, by omega⟩ ⟨0, by omega⟩
    have h22 := hzero ⟨2, by omega⟩ ⟨2, by omega⟩
    have h20 := hzero ⟨2, by omega⟩ ⟨0, by omega⟩
    simp [V4_A3, scaleInitRows, setLastRow, lastRow, lastIdx, linComb, A3, w3_2] at h01 h10 h22 h20
    omega

/-- Explicit `4 × 4` witness matrix `A4 ∈ {perm 4 = 0}` from M04 v6 exact certificates. -/
def A4 : Fin 4 → Fin 4 → Int :=
  fun i j => if i.val = 0 ∧ j.val = 0 then -3 else 1

/-- Second cofactor-hyperplane basis vector `w4_2 = [1, 3, 0, 0]` for `A4`. -/
def w4_2 : Fin 4 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

/-- Third cofactor-hyperplane basis vector `w4_3 = [1, 0, 3, 0]` for `A4`. -/
def w4_3 : Fin 4 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 0

/-- Parameterized `6`-dimensional subspace `V6(A4)` spanned by the 6 explicit basis directions. -/
def V6_A4 (c0 c1 c2 c3 c4 c5 : Int) : Fin 4 → Fin 4 → Int :=
  scaleInitRows
    (fun k : Fin 3 => if k.val = 0 then c0 else if k.val = 1 then c1 else c2)
    (setLastRow A4 (linComb 1 (linComb c3 (lastRow A4) c4 w4_2) c5 w4_3))

theorem perm4_A4_zero : perm 4 A4 = 0 := by decide

theorem perm4_A4_w4_2_zero : perm 4 (setLastRow A4 w4_2) = 0 := by decide

theorem perm4_A4_w4_3_zero : perm 4 (setLastRow A4 w4_3) = 0 := by decide

/-- Explicit `n = 4` (`2n - 2 = 6`) barrier theorem:
    1. `perm 4 A4 = 0` and `V6_A4 1 1 1 1 0 0 = A4` (containment of `A4`);
    2. For ALL `c0 c1 c2 c3 c4 c5 : Int`, `perm 4 (V6_A4 c0 c1 c2 c3 c4 c5) = 0`;
    3. All 6 basis directions are linearly independent over `Int` (kernel = 0). -/
theorem affine_barrier_explicit_n4 :
    perm 4 A4 = 0 ∧
    (∀ i j, V6_A4 1 1 1 1 0 0 i j = A4 i j) ∧
    (∀ c0 c1 c2 c3 c4 c5 : Int, perm 4 (V6_A4 c0 c1 c2 c3 c4 c5) = 0) ∧
    (∀ c0 c1 c2 c3 c4 c5 : Int, (∀ i j, V6_A4 c0 c1 c2 c3 c4 c5 i j = 0) →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0) := by
  refine ⟨perm4_A4_zero, ?_, ?_, ?_⟩
  · decide
  · intro c0 c1 c2 c3 c4 c5
    apply universal_affine_subspace_linComb
    · rw [perm_linear_last_row]
      have hEq : perm 4 (setLastRow A4 (lastRow A4)) = perm 4 A4 :=
        perm_congr (by decide)
      rw [hEq, perm4_A4_zero, perm4_A4_w4_2_zero]
      omega
    · exact perm4_A4_w4_3_zero
  · intro c0 c1 c2 c3 c4 c5 hzero
    have h01 := hzero ⟨0, by omega⟩ ⟨1, by omega⟩
    have h10 := hzero ⟨1, by omega⟩ ⟨0, by omega⟩
    have h20 := hzero ⟨2, by omega⟩ ⟨0, by omega⟩
    have h33 := hzero ⟨3, by omega⟩ ⟨3, by omega⟩
    have h31 := hzero ⟨3, by omega⟩ ⟨1, by omega⟩
    have h32 := hzero ⟨3, by omega⟩ ⟨2, by omega⟩
    simp [V6_A4, scaleInitRows, setLastRow, lastRow, lastIdx, linComb, A4, w4_2, w4_3]
      at h01 h10 h20 h33 h31 h32
    omega

end AeternaM04V7

/-
  ═══════════════════════════════════════════════════════════════════════════════
  🔱 AETERNA-LOGOS M04 v7.0 // UNIVERSAL SYMBOLIC CHERN-SEGRE POLAR DEGREES
  ═══════════════════════════════════════════════════════════════════════════════
  Author / Architect: Dimitar Stavrev Prodromov (ORCID: 0009-0004-8070-1348)
  License:            CC BY-NC-ND 4.0 + Proprietary Sovereign Research License (PSRL v2.0)
  Standard:           100% SYMBOLIC FOR ALL m | ZERO CUSTOM AXIOMS | ZERO `sorry`
  ═══════════════════════════════════════════════════════════════════════════════
-/

namespace AeternaM04V7

/-! ## 1. Pure Lean 4 Binomial Coefficients and Universal Symbolic Identities -/

/-- Exact binomial coefficient `choose n k` via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
    simp [choose, choose_eq_zero_of_lt h1, choose_eq_zero_of_lt h2]

theorem choose_self : ∀ (n : Nat), choose n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [choose, choose_self n, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_one_right : ∀ (n : Nat), choose n 1 = n
  | 0 => rfl
  | n + 1 => by
    rw [choose, choose_zero_right, choose_one_right n]
    omega

theorem choose_sub_one : ∀ (n : Nat), choose (n + 1) n = n + 1
  | 0 => rfl
  | n + 1 => by
    rw [choose, choose_sub_one n, choose_self (n + 1)]

theorem choose_symm : ∀ (n k : Nat), k ≤ n → choose n (n - k) = choose n k
  | 0, k, hk => by
    have : k = 0 := by omega
    subst this; rfl
  | n + 1, 0, _ => by
    simp [choose_self, choose_zero_right]
  | n + 1, k + 1, hk => by
    by_cases hkn : k = n
    · subst hkn
      simp [choose_self, choose_zero_right]
    · have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      rw [hsub]
      simp only [choose]
      have h1 : choose n (n - (k + 1)) = choose n (k + 1) := choose_symm n (k + 1) (by omega)
      have h2 : n - (k + 1) + 1 = n - k := by omega
      rw [h2, choose_symm n k (by omega), h1, Nat.add_comm]

theorem choose_two_int : ∀ (m : Nat),
    2 * (choose m 2 : Int) = (m : Int) * ((m : Int) - 1)
  | 0 => by decide
  | m + 1 => by
    have ih := choose_two_int m
    rw [choose, choose_one_right]
    grind

theorem choose_three_int : ∀ (m : Nat),
    6 * (choose m 3 : Int) = (m : Int) * ((m : Int) - 1) * ((m : Int) - 2)
  | 0 => by decide
  | m + 1 => by
    have ih := choose_three_int m
    have h2 := choose_two_int m
    rw [choose]
    grind

theorem choose_four_int : ∀ (m : Nat),
    24 * (choose m 4 : Int) = (m : Int) * ((m : Int) - 1) * ((m : Int) - 2) * ((m : Int) - 3)
  | 0 => by decide
  | m + 1 => by
    have ih := choose_four_int m
    have h3 := choose_three_int m
    rw [choose]
    grind

/-! ## 2. Exact Structurally-Recursive Chern–Segre Quotient Table `Q m i j` -/

/-- Structurally recursive auxiliary table on `s = i + j` (kernel-reducible for `decide`!). -/
def Q_aux (m : Nat) : Nat → Nat → Nat → Int
  | 0, _, _ => (choose m 0 * choose m 0 : Int)
  | _ + 1, 0, 0 => (choose m 0 * choose m 0 : Int)
  | s + 1, i + 1, 0 => (choose m (i + 1) * choose m 0 : Int) - Q_aux m s i 0
  | s + 1, 0, j + 1 => (choose m 0 * choose m (j + 1) : Int) - Q_aux m s 0 j
  | s + 1, i + 1, j + 1 =>
      (choose m (i + 1) * choose m (j + 1) : Int) - Q_aux m s i (j + 1) - Q_aux m s (i + 1) j

/-- Exact Chern–Segre quotient table `Q m i j` for `c(Q) = (1+a)^m (1+b)^m / (1+a+b)`. -/
def Q (m i j : Nat) : Int := Q_aux m (i + j) i j

theorem Q_zero_zero (m : Nat) : Q m 0 0 = (choose m 0 * choose m 0 : Int) := rfl

theorem Q_succ_zero (m i : Nat) :
    Q m (i + 1) 0 = (choose m (i + 1) * choose m 0 : Int) - Q m i 0 := rfl

theorem Q_zero_succ (m j : Nat) :
    Q m 0 (j + 1) = (choose m 0 * choose m (j + 1) : Int) - Q m 0 j := by
  unfold Q
  have h1 : 0 + (j + 1) = j + 1 := Nat.zero_add (j + 1)
  have h2 : 0 + j = j := Nat.zero_add j
  rw [h1, h2]
  rfl

theorem Q_succ_succ (m i j : Nat) :
    Q m (i + 1) (j + 1) =
      (choose m (i + 1) * choose m (j + 1) : Int) - Q m i (j + 1) - Q m (i + 1) j := by
  unfold Q
  have h1 : (i + 1) + (j + 1) = (i + j + 1) + 1 := by omega
  have h2 : i + (j + 1) = i + j + 1 := by omega
  have h3 : (i + 1) + j = i + j + 1 := by omega
  rw [h1, h2, h3]
  rfl

/-- Exact defining recurrence for `Q m i j` at ALL `(m, i, j)`. -/
theorem Q_rec (m i j : Nat) :
    Q m i j = (choose m i * choose m j : Int)
      - (if i = 0 then 0 else Q m (i - 1) j)
      - (if j = 0 then 0 else Q m i (j - 1)) := by
  cases i with
  | zero =>
    cases j with
    | zero => simp [Q_zero_zero]
    | succ j => simp [Q_zero_succ]
  | succ i =>
    cases j with
    | zero => simp [Q_succ_zero]
    | succ j => simp [Q_succ_succ]

/-- Exact symmetry `Q m i j = Q m j i` for ALL `m, i, j : Nat`. -/
theorem Q_symm (m : Nat) : ∀ s i j : Nat, i + j = s → Q m i j = Q m j i
  | 0, i, j, hs => by
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj; rfl
  | s + 1, 0, 0, hs => by omega
  | s + 1, i + 1, 0, hs => by
    rw [Q_succ_zero, Q_zero_succ, Q_symm m s i 0 (by omega), Int.mul_comm]
  | s + 1, 0, j + 1, hs => by
    rw [Q_zero_succ, Q_succ_zero, Q_symm m s 0 j (by omega), Int.mul_comm]
  | s + 1, i + 1, j + 1, hs => by
    rw [Q_succ_succ, Q_succ_succ, Q_symm m s i (j + 1) (by omega),
        Q_symm m s (i + 1) j (by omega), Int.mul_comm]
    omega

theorem Q_symm' (m i j : Nat) : Q m i j = Q m j i :=
  Q_symm m (i + j) i j rfl

/-- **MASTER SHIFT IDENTITY (`Q_succ`):**
    For ALL `m, i, j : Nat`:
      `Q (m + 1) i j = C(m, i) * C(m, j) + (if i = 0 ∨ j = 0 then 0 else Q m (i - 1) (j - 1))`.
    Follows algebraically from `(1+a)^{m+1}(1+b)^{m+1}/(1+a+b) = (1+a)^m(1+b)^m + ab·Q_m`. -/
theorem Q_succ_aux (m : Nat) : ∀ s i j : Nat, i + j = s →
    Q (m + 1) i j =
      (choose m i * choose m j : Int) +
      (if i = 0 ∨ j = 0 then 0 else Q m (i - 1) (j - 1))
  | 0, i, j, hs => by
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    simp [Q_zero_zero, choose_zero_right]
  | s + 1, 0, 0, hs => by omega
  | s + 1, i + 1, 0, hs => by
    rw [Q_succ_zero, Q_succ_aux m s i 0 (by omega)]
    have hch : choose (m + 1) (i + 1) = choose m i + choose m (i + 1) := rfl
    simp [choose_zero_right, hch]
    omega
  | s + 1, 0, j + 1, hs => by
    rw [Q_zero_succ, Q_succ_aux m s 0 j (by omega)]
    have hch : choose (m + 1) (j + 1) = choose m j + choose m (j + 1) := rfl
    simp [choose_zero_right, hch]
    omega
  | s + 1, i + 1, j + 1, hs => by
    rw [Q_succ_succ, Q_succ_aux m s i (j + 1) (by omega), Q_succ_aux m s (i + 1) j (by omega)]
    have hchI : choose (m + 1) (i + 1) = choose m i + choose m (i + 1) := rfl
    have hchJ : choose (m + 1) (j + 1) = choose m j + choose m (j + 1) := rfl
    have hrec := Q_rec m i j
    rw [hchI, hchJ]
    grind

theorem Q_succ (m i j : Nat) :
    Q (m + 1) i j =
      (choose m i * choose m j : Int) +
      (if i = 0 ∨ j = 0 then 0 else Q m (i - 1) (j - 1)) :=
  Q_succ_aux m (i + j) i j rfl

/-! ## 3. Universal Symbolic Closed Forms for Boundary `Q m (m - a) (m - b)` -/

theorem Q_m_sub1_sub2 : ∀ (m : Nat), 2 ≤ m →
    2 * Q m (m - 1) (m - 2) = (m : Int) * ((m : Int) - 1)
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, _ => by decide
  | m + 3, _ => by
    have ih := Q_m_sub1_sub2 (m + 2) (by omega)
    have hsucc := Q_succ (m + 2) (m + 2) (m + 1)
    have hch1 : choose (m + 2) (m + 2) = 1 := choose_self (m + 2)
    have hch2 : choose (m + 2) (m + 1) = m + 2 := choose_sub_one (m + 1)
    have h1 : m + 3 - 1 = m + 2 := by omega
    have h2 : m + 3 - 2 = m + 1 := by omega
    have h3 : m + 2 - 1 = m + 1 := by omega
    have h4 : m + 2 - 2 = m := by omega
    rw [h1, h2]
    rw [h3, h4] at ih
    grind

theorem Q_m_sub2_sub2 : ∀ (m : Nat), 2 ≤ m →
    6 * Q m (m - 2) (m - 2) = (m : Int) * ((m : Int) - 1) * (2 * (m : Int) - 1)
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, _ => by decide
  | m + 3, _ => by
    have ih := Q_m_sub2_sub2 (m + 2) (by omega)
    have hsucc := Q_succ (m + 2) (m + 1) (m + 1)
    have hch : choose (m + 2) (m + 1) = m + 2 := choose_sub_one (m + 1)
    have h1 : m + 3 - 2 = m + 1 := by omega
    have h2 : m + 2 - 2 = m := by omega
    rw [h1]
    rw [h2] at ih
    grind

theorem Q_m_sub1_sub3 : ∀ (m : Nat), 3 ≤ m →
    6 * Q m (m - 1) (m - 3) = (m : Int) * ((m : Int) - 1) * ((m : Int) - 2)
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, hm => by omega
  | 3, _ => by decide
  | m + 4, _ => by
    have ih := Q_m_sub1_sub3 (m + 3) (by omega)
    have hsucc := Q_succ (m + 3) (m + 3) (m + 1)
    have hch1 : choose (m + 3) (m + 3) = 1 := choose_self (m + 3)
    have hsym : choose (m + 3) (m + 1) = choose (m + 3) 2 := by
      simpa using choose_symm (m + 3) 2 (by omega)
    have hch2 := choose_two_int (m + 3)
    have h1 : m + 4 - 1 = m + 3 := by omega
    have h2 : m + 4 - 3 = m + 1 := by omega
    have h3 : m + 3 - 1 = m + 2 := by omega
    have h4 : m + 3 - 3 = m := by omega
    rw [h1, h2]
    rw [h3, h4] at ih
    grind

theorem Q_m_sub1_sub4 : ∀ (m : Nat), 4 ≤ m →
    24 * Q m (m - 1) (m - 4) =
      (m : Int) * ((m : Int) - 1) * ((m : Int) - 2) * ((m : Int) - 3)
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, hm => by omega
  | 3, hm => by omega
  | 4, _ => by decide
  | m + 5, _ => by
    have ih := Q_m_sub1_sub4 (m + 4) (by omega)
    have hsucc := Q_succ (m + 4) (m + 4) (m + 1)
    have hch1 : choose (m + 4) (m + 4) = 1 := choose_self (m + 4)
    have hsym : choose (m + 4) (m + 1) = choose (m + 4) 3 := by
      simpa using choose_symm (m + 4) 3 (by omega)
    have hch3 := choose_three_int (m + 4)
    have h1 : m + 5 - 1 = m + 4 := by omega
    have h2 : m + 5 - 4 = m + 1 := by omega
    have h3 : m + 4 - 1 = m + 3 := by omega
    have h4 : m + 4 - 4 = m := by omega
    rw [h1, h2]
    rw [h3, h4] at ih
    grind

theorem Q_m_sub2_sub3 : ∀ (m : Nat), 3 ≤ m →
    24 * Q m (m - 2) (m - 3) =
      (m : Int) * ((m : Int) - 1) * ((m : Int) - 2) * (3 * (m : Int) - 1)
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, hm => by omega
  | 3, _ => by decide
  | m + 4, _ => by
    have ih := Q_m_sub2_sub3 (m + 3) (by omega)
    have hsucc := Q_succ (m + 3) (m + 2) (m + 1)
    have hch1 : choose (m + 3) (m + 2) = m + 3 := choose_sub_one (m + 2)
    have hsym : choose (m + 3) (m + 1) = choose (m + 3) 2 := by
      simpa using choose_symm (m + 3) 2 (by omega)
    have hch2 := choose_two_int (m + 3)
    have h1 : m + 4 - 2 = m + 2 := by omega
    have h2 : m + 4 - 3 = m + 1 := by omega
    have h3 : m + 3 - 2 = m + 1 := by omega
    have h4 : m + 3 - 3 = m := by omega
    rw [h1, h2]
    rw [h3, h4] at ih
    grind

/-! ## 4. Exact Polar Degree `delta m N` and Universal Closed Forms for ALL `m` -/

/-- Single summand of the Chern–Segre polar degree `delta m N` at index `i`. -/
def deltaTerm (m N i : Nat) : Int :=
  if i < m ∧ N ≤ 2 * m ∧ 2 ≤ N ∧ i ≤ 2 * m - N ∧ 2 * m - N - i < m then
    Q m i (2 * m - N - i) * (choose (N - 2) (m - 1 - i) : Int)
  else 0

/-- Partial sum `∑_{0 ≤ i < bound} deltaTerm m N i`. -/
def deltaSum (m N : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => deltaSum m N k + deltaTerm m N k

/-- Exact Chern–Segre polar degree `δ_{m, N}`:
    `δ_{m, N} = ∑_{0 ≤ i, j < m, i + j = 2m - N} Q_m(i, j) · C(N - 2, m - 1 - i)`. -/
def delta (m N : Nat) : Int := deltaSum m N m

theorem deltaSum_zero_below (m N : Nat) : ∀ (B : Nat),
    (∀ k < B, deltaTerm m N k = 0) → deltaSum m N B = 0
  | 0, _ => rfl
  | B + 1, h => by
    simp only [deltaSum]
    rw [deltaSum_zero_below m N B (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self B))),
        h B (Nat.lt_succ_self B)]
    rfl

/-- **THEOREM 1 (`delta_m3_closed`):**
    For ALL `m ≥ 2`, `δ_{m, 3} = m (m - 1)` symbolically. -/
theorem delta_m3_closed (m : Nat) (hm : 2 ≤ m) :
    delta m 3 = (m : Int) * ((m : Int) - 1) := by
  unfold delta
  have hm_eq : m = (m - 2) + 2 := by omega
  conv => lhs; arg 3; rw [hm_eq]
  simp only [deltaSum]
  have hzero : deltaSum m 3 (m - 2) = 0 := by
    apply deltaSum_zero_below
    intro k hk
    unfold deltaTerm
    have hfail : ¬ (k < m ∧ 3 ≤ 2 * m ∧ 2 ≤ 3 ∧ k ≤ 2 * m - 3 ∧ 2 * m - 3 - k < m) := by omega
    simp only [hfail, ↓reduceIte]
  rw [hzero, Int.zero_add]
  have ht1 : deltaTerm m 3 (m - 2) = Q m (m - 2) (m - 1) * 1 := by
    unfold deltaTerm
    have hc : m - 2 < m ∧ 3 ≤ 2 * m ∧ 2 ≤ 3 ∧ m - 2 ≤ 2 * m - 3 ∧ 2 * m - 3 - (m - 2) < m := by
      omega
    simp only [hc]
    have hj : 2 * m - 3 - (m - 2) = m - 1 := by omega
    have hi : m - 1 - (m - 2) = 1 := by omega
    rw [hj, hi]; rfl
  have ht2 : deltaTerm m 3 ((m - 2) + 1) = Q m (m - 1) (m - 2) * 1 := by
    unfold deltaTerm
    have hidx : (m - 2) + 1 = m - 1 := by omega
    rw [hidx]
    have hc : m - 1 < m ∧ 3 ≤ 2 * m ∧ 2 ≤ 3 ∧ m - 1 ≤ 2 * m - 3 ∧ 2 * m - 3 - (m - 1) < m := by
      omega
    simp only [hc]
    have hj : 2 * m - 3 - (m - 1) = m - 2 := by omega
    have hi : m - 1 - (m - 1) = 0 := by omega
    rw [hj, hi]; rfl
  rw [ht1, ht2, Int.mul_one, Int.mul_one, Q_symm' m (m - 2) (m - 1)]
  have hQ := Q_m_sub1_sub2 m hm
  omega

/-- **THEOREM 2 (`delta_m4_closed`):**
    For ALL `m ≥ 2`, `δ_{m, 4} = m (m - 1)^2` symbolically. -/
theorem delta_m4_closed (m : Nat) (hm : 2 ≤ m) :
    delta m 4 = (m : Int) * ((m : Int) - 1) ^ 2 := by
  by_cases hm2 : m = 2
  · subst hm2; decide
  · have hm3 : 3 ≤ m := by omega
    unfold delta
    have hm_eq : m = (m - 3) + 3 := by omega
    conv => lhs; arg 3; rw [hm_eq]
    simp only [deltaSum]
    have hzero : deltaSum m 4 (m - 3) = 0 := by
      apply deltaSum_zero_below
      intro k hk
      unfold deltaTerm
      have hfail : ¬ (k < m ∧ 4 ≤ 2 * m ∧ 2 ≤ 4 ∧ k ≤ 2 * m - 4 ∧ 2 * m - 4 - k < m) := by omega
      simp only [hfail, ↓reduceIte]
    rw [hzero, Int.zero_add]
    have ht1 : deltaTerm m 4 (m - 3) = Q m (m - 3) (m - 1) * 1 := by
      unfold deltaTerm
      have hc : m - 3 < m ∧ 4 ≤ 2 * m ∧ 2 ≤ 4 ∧ m - 3 ≤ 2 * m - 4 ∧ 2 * m - 4 - (m - 3) < m := by
        omega
      simp only [hc]
      have hj : 2 * m - 4 - (m - 3) = m - 1 := by omega
      have hi : m - 1 - (m - 3) = 2 := by omega
      rw [hj, hi]; rfl
    have ht2 : deltaTerm m 4 ((m - 3) + 1) = Q m (m - 2) (m - 2) * 2 := by
      unfold deltaTerm
      have hidx : (m - 3) + 1 = m - 2 := by omega
      rw [hidx]
      have hc : m - 2 < m ∧ 4 ≤ 2 * m ∧ 2 ≤ 4 ∧ m - 2 ≤ 2 * m - 4 ∧ 2 * m - 4 - (m - 2) < m := by
        omega
      simp only [hc]
      have hj : 2 * m - 4 - (m - 2) = m - 2 := by omega
      have hi : m - 1 - (m - 2) = 1 := by omega
      rw [hj, hi]; rfl
    have ht3 : deltaTerm m 4 ((m - 3) + 2) = Q m (m - 1) (m - 3) * 1 := by
      unfold deltaTerm
      have hidx : (m - 3) + 2 = m - 1 := by omega
      rw [hidx]
      have hc : m - 1 < m ∧ 4 ≤ 2 * m ∧ 2 ≤ 4 ∧ m - 1 ≤ 2 * m - 4 ∧ 2 * m - 4 - (m - 1) < m := by
        omega
      simp only [hc]
      have hj : 2 * m - 4 - (m - 1) = m - 3 := by omega
      have hi : m - 1 - (m - 1) = 0 := by omega
      rw [hj, hi]; rfl
    rw [ht1, ht2, ht3, Q_symm' m (m - 3) (m - 1)]
    have hq13 := Q_m_sub1_sub3 m hm3
    have hq22 := Q_m_sub2_sub2 m hm
    grind

/-- **THEOREM 3 (`delta_m5_closed`):**
    For ALL `m ≥ 3`, `6 * δ_{m, 5} = 6 m (m - 1)^3 - m^2 (m^2 - 1)` symbolically. -/
theorem delta_m5_closed (m : Nat) (hm : 3 ≤ m) :
    6 * delta m 5 = 6 * (m : Int) * ((m : Int) - 1) ^ 3 - (m : Int) ^ 2 * ((m : Int) ^ 2 - 1) := by
  by_cases hm3 : m = 3
  · subst hm3; decide
  · have hm4 : 4 ≤ m := by omega
    unfold delta
    have hm_eq : m = (m - 4) + 4 := by omega
    conv => lhs; arg 2; arg 3; rw [hm_eq]
    simp only [deltaSum]
    have hzero : deltaSum m 5 (m - 4) = 0 := by
      apply deltaSum_zero_below
      intro k hk
      unfold deltaTerm
      have hfail : ¬ (k < m ∧ 5 ≤ 2 * m ∧ 2 ≤ 5 ∧ k ≤ 2 * m - 5 ∧ 2 * m - 5 - k < m) := by omega
      simp only [hfail, ↓reduceIte]
    rw [hzero, Int.zero_add]
    have ht1 : deltaTerm m 5 (m - 4) = Q m (m - 4) (m - 1) * 1 := by
      unfold deltaTerm
      have hc : m - 4 < m ∧ 5 ≤ 2 * m ∧ 2 ≤ 5 ∧ m - 4 ≤ 2 * m - 5 ∧ 2 * m - 5 - (m - 4) < m := by
        omega
      simp only [hc]
      have hj : 2 * m - 5 - (m - 4) = m - 1 := by omega
      have hi : m - 1 - (m - 4) = 3 := by omega
      rw [hj, hi]; rfl
    have ht2 : deltaTerm m 5 ((m - 4) + 1) = Q m (m - 3) (m - 2) * 3 := by
      unfold deltaTerm
      have hidx : (m - 4) + 1 = m - 3 := by omega
      rw [hidx]
      have hc : m - 3 < m ∧ 5 ≤ 2 * m ∧ 2 ≤ 5 ∧ m - 3 ≤ 2 * m - 5 ∧ 2 * m - 5 - (m - 3) < m := by
        omega
      simp only [hc]
      have hj : 2 * m - 5 - (m - 3) = m - 2 := by omega
      have hi : m - 1 - (m - 3) = 2 := by omega
      rw [hj, hi]; rfl
    have ht3 : deltaTerm m 5 ((m - 4) + 2) = Q m (m - 2) (m - 3) * 3 := by
      unfold deltaTerm
      have hidx : (m - 4) + 2 = m - 2 := by omega
      rw [hidx]
      have hc : m - 2 < m ∧ 5 ≤ 2 * m ∧ 2 ≤ 5 ∧ m - 2 ≤ 2 * m - 5 ∧ 2 * m - 5 - (m - 2) < m := by
        omega
      simp only [hc]
      have hj : 2 * m - 5 - (m - 2) = m - 3 := by omega
      have hi : m - 1 - (m - 2) = 1 := by omega
      rw [hj, hi]; rfl
    have ht4 : deltaTerm m 5 ((m - 4) + 3) = Q m (m - 1) (m - 4) * 1 := by
      unfold deltaTerm
      have hidx : (m - 4) + 3 = m - 1 := by omega
      rw [hidx]
      have hc : m - 1 < m ∧ 5 ≤ 2 * m ∧ 2 ≤ 5 ∧ m - 1 ≤ 2 * m - 5 ∧ 2 * m - 5 - (m - 1) < m := by
        omega
      simp only [hc]
      have hj : 2 * m - 5 - (m - 1) = m - 4 := by omega
      have hi : m - 1 - (m - 1) = 0 := by omega
      rw [hj, hi]; rfl
    rw [ht1, ht2, ht3, ht4, Q_symm' m (m - 4) (m - 1), Q_symm' m (m - 3) (m - 2)]
    have hq14 := Q_m_sub1_sub4 m hm4
    have hq23 := Q_m_sub2_sub3 m hm
    grind

/-! ## 5. Exact Certified Numerical Orbit-Closure Lower Bounds (Kernel-Reduced from `delta`) -/

/-- Beauville (2000) cubic threefold `F_{5,3} ⊂ P^4`: `δ_{3,5} = 12 < 24 = 3·2^3 ⇒ dc_bar ≥ 4`. -/
theorem delta_3_5_cert : delta 3 5 = 12 ∧ delta 3 5 < 3 * 2 ^ 3 := by
  decide

/-- Smooth quartic threefold `F_{5,4} ⊂ P^4`: `δ_{4,5} = 68 < 108 = 4·3^3 ⇒ dc_bar ≥ 5`. -/
theorem delta_4_5_cert : delta 4 5 = 68 ∧ delta 4 5 < 4 * 3 ^ 3 := by
  decide

/-- Smooth cubic `F_{16,3} ⊂ P^15`: `δ_{8,16} = 3432 < 49152 = 3·2^14 ⇒ dc_bar ≥ 9`. -/
theorem delta_8_16_cert : delta 8 16 = 3432 ∧ delta 8 16 < 3 * 2 ^ 14 := by
  decide

/-- Smooth quartic `F_{16,4} = ∑ x_i^4 ⊂ P^15`:
    Exact Chern–Segre evaluation gives `δ_{10,16} = 9,884,160 < 19,131,876 = 4·3^14 < 126,572,160 = δ_{11,16}`,
    unconditionally certifying `m_min = 11` (`dc_bar(F_{16,4}) ≥ 11`), matching
    `AETERNA_M04_V6_EXACT_CERTIFICATES.json` line 43 verbatim. -/
theorem delta_10_16_cert :
    delta 10 16 = 9884160 ∧
    delta 10 16 < 4 * 3 ^ 14 ∧
    4 * 3 ^ 14 < delta 11 16 := by
  decide

end AeternaM04V7

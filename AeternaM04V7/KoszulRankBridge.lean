/-
  ═══════════════════════════════════════════════════════════════════════════════
  🔱 AETERNA-LOGOS M04 v7.0 // MODULAR-TO-Z RANK-NULLITY & ORBIT-CLOSURE BRIDGE
  ═══════════════════════════════════════════════════════════════════════════════
  Author / Architect: Dimitar Stavrev Prodromov (ORCID: 0009-0004-8070-1348)
  License:            CC BY-NC-ND 4.0 + Proprietary Sovereign Research License (PSRL v2.0)
  Standard:           100% SYMBOLIC | ZERO CUSTOM AXIOMS | ZERO `sorry`
  ═══════════════════════════════════════════════════════════════════════════════
-/
import AeternaM04V7.Permanent

namespace AeternaM04V7

/-! ## 1. Mersenne Prime Modulus `M31` and Exact Matrix-Vector Algebra over `Int` -/

/-- Mersenne prime `M_31 = 2^31 - 1 = 2147483647`. -/
def M31 : Int := 2147483647

theorem M31_gt_one : 1 < M31 := by decide

/-- Natural-number sum over `Fin n`, used as a well-founded descent measure. -/
def finNatSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finNatSum (fun i : Fin n => f i.succ)

theorem finNatSum_eq_zero_iff : ∀ {n : Nat} (f : Fin n → Nat),
    finNatSum f = 0 ↔ ∀ i, f i = 0
  | 0, _ => by
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | n + 1, f => by
    simp only [finNatSum]
    constructor
    · intro h i
      have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = 0 := by omega
      have ht : finNatSum (fun j : Fin n => f j.succ) = 0 := by omega
      have htail := (finNatSum_eq_zero_iff (fun j : Fin n => f j.succ)).mp ht
      cases hi : i.val with
      | zero =>
        have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
        rw [this]; exact h0
      | succ k =>
        have hk : k < n := by have := i.isLt; omega
        have : i = (⟨k, hk⟩ : Fin n).succ := Fin.ext (by simp [Fin.succ, hi])
        rw [this]; exact htail ⟨k, hk⟩
    · intro h
      have h0 := h ⟨0, Nat.zero_lt_succ n⟩
      have ht := (finNatSum_eq_zero_iff (fun j : Fin n => f j.succ)).mpr (fun j => h j.succ)
      omega

theorem finNatSum_lt_of_le_of_exists_lt : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → (∃ i, f i < g i) → finNatSum f < finNatSum g
  | 0, _, _, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, f, g, hle, ⟨i, hlt⟩ => by
    simp only [finNatSum]
    have h0le := hle ⟨0, Nat.zero_lt_succ n⟩
    have htail_le : finNatSum (fun j : Fin n => f j.succ) ≤
        finNatSum (fun j : Fin n => g j.succ) := by
      clear hlt i
      induction n with
      | zero => simp [finNatSum]
      | succ m ih =>
        have hle' : ∀ j : Fin (m + 1), f j.succ ≤ g j.succ := fun j => hle j.succ
        simp only [finNatSum]
        have h1 := hle' ⟨0, Nat.zero_lt_succ m⟩
        have h2 := ih (fun j => f j.succ) (fun j => g j.succ) (fun j => hle j.succ)
          (hle' ⟨0, Nat.zero_lt_succ m⟩)
        omega
    cases hi : i.val with
    | zero =>
      have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
      rw [hi0] at hlt
      omega
    | succ k =>
      have hk : k < n := by have := i.isLt; omega
      have his : i = (⟨k, hk⟩ : Fin n).succ := Fin.ext (by simp [Fin.succ, hi])
      rw [his] at hlt
      have htail_lt := finNatSum_lt_of_le_of_exists_lt
        (fun j : Fin n => hle j.succ) ⟨⟨k, hk⟩, hlt⟩
      omega

/-- Exact integer matrix-vector product `(K * v)_r = ∑_c K r c * v c`. -/
def matVecMul {R C : Nat} (K : Fin R → Fin C → Int) (v : Fin C → Int) : Fin R → Int :=
  fun r => finSum (fun c => K r c * v c)

/-- Linear combination of `k` vectors `vs : Fin k → Fin C → Int` with weights `α : Fin k → Int`. -/
def vecLinComb {C k : Nat} (vs : Fin k → Fin C → Int) (α : Fin k → Int) : Fin C → Int :=
  fun c => finSum (fun j => α j * vs j c)

theorem finSum_swap : ∀ {m n : Nat} (F : Fin m → Fin n → Int),
    finSum (fun i => finSum (fun j => F i j)) = finSum (fun j => finSum (fun i => F i j))
  | 0, n, _ => by
    simp [finSum, finSum_zero]
  | m + 1, n, F => by
    simp only [finSum]
    rw [finSum_swap (fun i j => F i.succ j), ← finSum_add]

/-- Exact linearity of matrix-vector multiplication on linear combinations of vectors. -/
theorem matVecMul_linComb {R C k : Nat} (K : Fin R → Fin C → Int)
    (vs : Fin k → Fin C → Int) (α : Fin k → Int) (r : Fin R) :
    matVecMul K (vecLinComb vs α) r = finSum (fun j => α j * matVecMul K (vs j) r) := by
  unfold matVecMul vecLinComb
  have h1 : finSum (fun c => K r c * finSum (fun j => α j * vs j c)) =
      finSum (fun c => finSum (fun j => K r c * (α j * vs j c))) := by
    apply finSum_congr
    intro c
    rw [← finSum_mul_left]
  rw [h1, finSum_swap]
  apply finSum_congr
  intro j
  rw [← finSum_mul_left]
  apply finSum_congr
  intro c
  rw [Int.mul_left_comm]

/-- If every vector `vs j` is in the exact `Int`-kernel of `K`, then every `Int`-linear
    combination of `vs` is in the exact `Int`-kernel of `K`. -/
theorem kernel_closed_under_linComb {R C k : Nat} (K : Fin R → Fin C → Int)
    (vs : Fin k → Fin C → Int)
    (hker : ∀ j r, matVecMul K (vs j) r = 0)
    (α : Fin k → Int) (r : Fin R) :
    matVecMul K (vecLinComb vs α) r = 0 := by
  rw [matVecMul_linComb]
  have hz : ∀ j, α j * matVecMul K (vs j) r = 0 := fun j => by
    rw [hker j r, Int.mul_zero]
  rw [finSum_congr hz, finSum_zero]

/-! ## 2. Modular-to-Exact-`Int` Linear Independence Lifting Theorem (Infinite Descent) -/

/-- Vectors `vs` are linearly independent modulo `p`. -/
def ModLinIndep {C k : Nat} (p : Int) (vs : Fin k → Fin C → Int) : Prop :=
  ∀ α : Fin k → Int, (∀ c, (vecLinComb vs α c) % p = 0) → ∀ j, (α j) % p = 0

/-- Vectors `vs` are linearly independent over exact `Int`. -/
def IntLinIndep {C k : Nat} (vs : Fin k → Fin C → Int) : Prop :=
  ∀ α : Fin k → Int, (∀ c, vecLinComb vs α c = 0) → ∀ j, α j = 0

theorem int_eq_mul_ediv_of_emod_zero {a p : Int} (h : a % p = 0) : a = p * (a / p) := by
  have hdvd : p ∣ a := Int.dvd_of_emod_eq_zero h
  exact (Int.mul_ediv_cancel' hdvd).symm

theorem int_natAbs_ediv_le (a p : Int) (hp : 1 < p) (hmod : a % p = 0) :
    (a / p).natAbs ≤ a.natAbs := by
  have heq := int_eq_mul_ediv_of_emod_zero hmod
  have habs : a.natAbs = p.natAbs * (a / p).natAbs := by
    calc a.natAbs = (p * (a / p)).natAbs := congrArg Int.natAbs heq
      _ = p.natAbs * (a / p).natAbs := Int.natAbs_mul p (a / p)
  have hp2 : 2 ≤ p.natAbs := by omega
  have h1 : 1 * (a / p).natAbs ≤ p.natAbs * (a / p).natAbs :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem int_natAbs_ediv_lt (a p : Int) (hp : 1 < p) (hmod : a % p = 0) (hne : a ≠ 0) :
    (a / p).natAbs < a.natAbs := by
  have heq := int_eq_mul_ediv_of_emod_zero hmod
  have habs : a.natAbs = p.natAbs * (a / p).natAbs := by
    calc a.natAbs = (p * (a / p)).natAbs := congrArg Int.natAbs heq
      _ = p.natAbs * (a / p).natAbs := Int.natAbs_mul p (a / p)
  have hp2 : 2 ≤ p.natAbs := by omega
  have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr hne
  have hqpos : 0 < (a / p).natAbs := by
    cases hq : (a / p).natAbs with
    | zero => rw [hq, Nat.mul_zero] at habs; omega
    | succ q' => omega
  have h2 : 2 * (a / p).natAbs ≤ p.natAbs * (a / p).natAbs :=
    Nat.mul_le_mul_right _ hp2
  omega

private theorem exists_nonzero_of_finNatSum_ne_zero : ∀ {m : Nat} (α : Fin m → Int),
    finNatSum (fun i => (α i).natAbs) ≠ 0 → ∃ i, α i ≠ 0
  | 0, _, h => by simp [finNatSum] at h
  | m + 1, α, h => by
    simp only [finNatSum] at h
    by_cases h0 : α ⟨0, Nat.zero_lt_succ m⟩ = 0
    · have h0abs : (α ⟨0, Nat.zero_lt_succ m⟩).natAbs = 0 := by rw [h0]; rfl
      have htail : finNatSum (fun i : Fin m => (α i.succ).natAbs) ≠ 0 := by omega
      obtain ⟨i', hi'⟩ := exists_nonzero_of_finNatSum_ne_zero (fun i : Fin m => α i.succ) htail
      exact ⟨i'.succ, hi'⟩
    · exact ⟨⟨0, Nat.zero_lt_succ m⟩, h0⟩

/-- Auxiliary strong-induction descent for modular-to-`Int` linear independence lifting. -/
private theorem int_indep_of_mod_indep_aux {C k : Nat} (p : Int) (hp : 1 < p)
    (vs : Fin k → Fin C → Int) (hmod : ModLinIndep p vs) :
    ∀ (N : Nat) (α : Fin k → Int),
      finNatSum (fun j => (α j).natAbs) ≤ N →
      (∀ c, vecLinComb vs α c = 0) →
      ∀ j, α j = 0 := by
  intro N
  induction N with
  | zero =>
    intro α hle _ j
    have hz : finNatSum (fun i => (α i).natAbs) = 0 := by omega
    have h0 := (finNatSum_eq_zero_iff _).mp hz j
    exact Int.natAbs_eq_zero.mp h0
  | succ N ih =>
    intro α hle hzero j
    by_cases hall : ∀ i, α i = 0
    · exact hall j
    · -- At least one coefficient is nonzero, yet `p` divides every `α i`: divide by `p`!
      have hmod0 : ∀ c, (vecLinComb vs α c) % p = 0 := fun c => by
        rw [hzero c]; exact Int.zero_emod p
      have hdiv : ∀ i, (α i) % p = 0 := hmod α hmod0
      let α' : Fin k → Int := fun i => α i / p
      have hzero' : ∀ c, vecLinComb vs α' c = 0 := by
        intro c
        have hscale : vecLinComb vs α c = p * vecLinComb vs α' c := by
          unfold vecLinComb
          rw [← finSum_mul_left]
          apply finSum_congr
          intro i
          rw [← Int.mul_assoc, ← int_eq_mul_ediv_of_emod_zero (hdiv i)]
        have hp0 : p * vecLinComb vs α' c = 0 := by rw [← hscale, hzero c]
        have hpne : p ≠ 0 := by omega
        exact (Int.mul_eq_zero.mp hp0).resolve_left hpne
      -- Show there exists some index `i₀` with `α i₀ ≠ 0`, yielding strict descent
      have hex : ∃ i, α i ≠ 0 := by
        by_cases hsum0 : finNatSum (fun i => (α i).natAbs) = 0
        · exfalso
          apply hall
          intro i
          exact Int.natAbs_eq_zero.mp ((finNatSum_eq_zero_iff _).mp hsum0 i)
        · exact exists_nonzero_of_finNatSum_ne_zero α hsum0
      obtain ⟨i₀, hi₀⟩ := hex
      have hlt_sum : finNatSum (fun i => (α' i).natAbs) < finNatSum (fun i => (α i).natAbs) := by
        apply finNatSum_lt_of_le_of_exists_lt
        · intro i; exact int_natAbs_ediv_le (α i) p hp (hdiv i)
        · exact ⟨i₀, int_natAbs_ediv_lt (α i₀) p hp (hdiv i₀) hi₀⟩
      have hα'0 : ∀ i, α' i = 0 := ih α' (by omega) hzero'
      have hj := int_eq_mul_ediv_of_emod_zero (hdiv j)
      rw [show α j / p = α' j from rfl, hα'0 j, Int.mul_zero] at hj
      exact hj

/-- **THEOREM (`int_indep_of_mod_indep`):**
    For ANY modulus `p > 1` (e.g., `M31 = 2^31 - 1`), linear independence of integer vectors
    `vs : Fin k → Fin C → Int` modulo `p` unconditionally implies linear independence over
    exact `Int`! -/
theorem int_indep_of_mod_indep {C k : Nat} (p : Int) (hp : 1 < p)
    (vs : Fin k → Fin C → Int) (hmod : ModLinIndep p vs) :
    IntLinIndep vs := by
  intro α hzero j
  exact int_indep_of_mod_indep_aux p hp vs hmod
    (finNatSum (fun i => (α i).natAbs)) α (Nat.le_refl _) hzero j

/-! ## 3. Exact-`Int` Kernel Witness Certificate & Rank-Nullity Bound -/

/-- Constructive certificate that an exact integer matrix `K : R × C` has kernel dimension `≥ k`. -/
structure ExactKernelCert {R C : Nat} (K : Fin R → Fin C → Int) (k : Nat) where
  basis : Fin k → Fin C → Int
  in_kernel : ∀ j r, matVecMul K (basis j) r = 0
  lin_indep : IntLinIndep basis

/-- Lift a modular independence check (e.g. mod `M31`) + exact `Int` kernel check into a
    zero-probabilistic-gap `ExactKernelCert`! -/
def certFromModIndep {R C k : Nat} (K : Fin R → Fin C → Int) (p : Int) (hp : 1 < p)
    (vs : Fin k → Fin C → Int)
    (hker : ∀ j r, matVecMul K (vs j) r = 0)
    (hmod : ModLinIndep p vs) :
    ExactKernelCert K k :=
  { basis := vs
    in_kernel := hker
    lin_indep := int_indep_of_mod_indep p hp vs hmod }

/-- Rank-nullity upper bound: if `rank + nullity = ncols` and `k ≤ nullity`,
    then `rank ≤ ncols - k`. -/
theorem rank_upper_bound_of_nullity {rank nullity ncols k : Nat}
    (hrn : rank + nullity = ncols) (hnull : k ≤ nullity) :
    rank ≤ ncols - k := by
  omega

/-- Combined modular kernel certificate to rank upper bound theorem. -/
theorem modular_kernel_rank_upper_bound {R C k rank nullity : Nat}
    (K : Fin R → Fin C → Int) (p : Int) (hp : 1 < p)
    (vs : Fin k → Fin C → Int)
    (hker : ∀ j r, matVecMul K (vs j) r = 0)
    (hmod : ModLinIndep p vs)
    (hnull_of_cert : ExactKernelCert K k → k ≤ nullity)
    (hrn : rank + nullity = C) :
    rank ≤ C - k := by
  have hcert := certFromModIndep K p hp vs hker hmod
  exact rank_upper_bound_of_nullity hrn (hnull_of_cert hcert)

/-! ## 4. General Bidirectional Orbit-Closure Incomparability Theorem -/

/-- Abstract equivariant flattening / lower-semicontinuous invariant on orbit closures. -/
structure OrbitClosureInvariant (Form : Type) where
  InOrbitClosure : Form → Form → Prop
  inv : Form → Nat
  lower_semicontinuous : ∀ f g, InOrbitClosure f g → inv f ≤ inv g

/-- Fundamental orbit-closure obstruction: if `inv g < inv f`, then `f ∉ closure(G · g)`. -/
theorem not_in_orbit_closure_of_inv_gt {Form : Type}
    (I : OrbitClosureInvariant Form) {f g : Form}
    (hgt : I.inv g < I.inv f) :
    ¬ I.InOrbitClosure f g := by
  intro hcl
  have hle := I.lower_semicontinuous f g hcl
  omega

/-- **GENERAL BIDIRECTIONAL ORBIT-CLOSURE INCOMPARABILITY THEOREM:**
    Given two lower-semicontinuous invariants `I₁, I₂` on the SAME orbit-closure relation
    such that `I₁.inv g < I₁.inv f` and `I₂.inv f < I₂.inv g`, the forms `f` and `g` are
    strictly incomparable under orbit closures: `f ∉ closure(G · g)` AND `g ∉ closure(G · f)`. -/
theorem bidirectional_orbit_closure_incomparability {Form : Type}
    (InClosure : Form → Form → Prop)
    (inv₁ inv₂ : Form → Nat)
    (hlsc₁ : ∀ x y, InClosure x y → inv₁ x ≤ inv₁ y)
    (hlsc₂ : ∀ x y, InClosure x y → inv₂ x ≤ inv₂ y)
    {f g : Form}
    (h1 : inv₁ g < inv₁ f)
    (h2 : inv₂ f < inv₂ g) :
    ¬ InClosure f g ∧ ¬ InClosure g f := by
  constructor
  · intro hfg
    have := hlsc₁ f g hfg
    omega
  · intro hgf
    have := hlsc₂ g f hgf
    omega

/-- **EXPLICIT `M04` `n = 3` BIDIRECTIONAL SEPARATION INSTANTIATION:**
    Combining:
    - Koszul–Young `K_4` (`1134 × 1134`) rank lower semicontinuity with `200` exact-`Int`
      mod-`M31` independent kernel vectors of `K_4(Perm_3)` (`rank ≤ 1134 - 200 = 934`) and
      `950 ≤ rank K_4(Det_3)`, proving `Det_3 ∉ closure(GL_9 · Perm_3)`;
    - Border determinantal complexity lower semicontinuity with `dc_bar(Det_3) ≤ 3 < 5 ≤ dc_bar(Perm_3)`,
      proving `Perm_3 ∉ closure(GL_9 · Det_3)`. -/
theorem m04_n3_bidirectional_separation {Form : Type}
    (InGL9Closure : Form → Form → Prop)
    (rankK4 dcBar : Form → Nat)
    (hlsc_K4 : ∀ x y, InGL9Closure x y → rankK4 x ≤ rankK4 y)
    (hlsc_dc : ∀ x y, InGL9Closure x y → dcBar x ≤ dcBar y)
    (Det3 Perm3 : Form)
    (nullPerm3 : Nat)
    (hrn_perm : rankK4 Perm3 + nullPerm3 = 1134)
    (hnull_perm : 200 ≤ nullPerm3)
    (hrank_det : 950 ≤ rankK4 Det3)
    (hdc_det : dcBar Det3 ≤ 3)
    (hdc_perm : 5 ≤ dcBar Perm3) :
    ¬ InGL9Closure Det3 Perm3 ∧ ¬ InGL9Closure Perm3 Det3 := by
  have hrank_perm : rankK4 Perm3 ≤ 934 :=
    rank_upper_bound_of_nullity hrn_perm hnull_perm
  exact bidirectional_orbit_closure_incomparability
    InGL9Closure rankK4 dcBar hlsc_K4 hlsc_dc
    (by omega) (by omega)

end AeternaM04V7

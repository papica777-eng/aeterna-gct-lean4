# AETERNA M04 v7.0 — Machine-Checked Symbolic Lean 4.37.1 Proofs in Geometric Complexity Theory

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25862606.svg)](https://doi.org/10.5281/zenodo.25862606)
[![Lean 4.37.1](https://img.shields.io/badge/Lean-4.37.1%20Core-2B6CB0.svg)](https://github.com/leanprover/lean4/releases/tag/v4.37.1)
[![Theorems](https://img.shields.io/badge/Symbolic%20Theorems-19%20Verified%20%7C%200%20sorry-16A34A.svg)](#2-what-is-unconditionally-proved-19-symbolic-theorems)

**Author:** Dimitar Stavrev Prodromov ([ORCID: 0009-0004-8070-1348](https://orcid.org/0009-0004-8070-1348))  
**Affiliation:** AETERNA Technologies EOOD (UIC/EIK: `209090912` · EC PIC: `865986222` · Pomorie, Bulgaria)  
**CERN Zenodo v7.0 DOI:** [10.5281/zenodo.25862606](https://doi.org/10.5281/zenodo.25862606) · **Concept DOI:** [10.5281/zenodo.22703194](https://doi.org/10.5281/zenodo.22703194)  
**Toolchain:** Pure Lean `4.37.1` Core (`leanprover/lean4:v4.37.1`) — **zero external dependencies, zero `sorry`, zero custom axioms**

---

## 1. Independent 1-Command Verification (< 10 seconds)

```bash
git clone https://github.com/papica777-eng/aeterna-gct-lean4.git
cd aeterna-gct-lean4
lake build
```

`lake build` compiles all 4 Lean modules (`11` Lake jobs) from scratch in ~8 seconds and prints `#print axioms` for every headline theorem. Every theorem depends **only** on Lean's standard core axioms (`propext`, `Classical.choice`, `Quot.sound`) or **no axioms at all** (`does not depend on any axioms`).

---

## 2. What Is Unconditionally Proved (19 Symbolic Theorems)

Unlike finite numerical checks or axiomatic schema wrappers, all theorems in `AeternaM04V7` are proved **symbolically over arbitrary dimensions $n \in \mathbb{N}$ and $m \in \mathbb{N}$** directly from constructive definitions:

### Module 1 — `AeternaM04V7/Permanent.lean`: Universal $(2n-2)$ Affine-Subspace Barrier ($\forall n \in \mathbb{N}$)
Constructively defines the $n \times n$ matrix permanent `perm : (n : Nat) → (Fin n → Fin n → Int) → Int` via Laplace expansion and proves:
- `perm3_eq`: Exact equivalence between `perm 3` and the 6-term $S_3$ permanent sum.
- `perm_scale_row` & `perm_scale_first_rows`: Exact row-scaling and multi-row product multilinearity for **all $n$**.
- `perm_linear_last_row`: Exact linearity in the last row for **all $n$**.
- **`universal_affine_subspace_barrier`** *(depends only on `[propext]`)*: For **every $n \in \mathbb{N}$**, every matrix $A$, every row-scaling tuple $t : \mathrm{Fin}\ n \to \mathbb{Z}$, and every vector $w$ in the cofactor hyperplane $\mathrm{perm}_{n+1}(\mathrm{setLastRow}\ A\ w) = 0$, the entire linear subspace $V_{2n-2}(A)$ vanishes identically under $\mathrm{perm}_{n+1}$.
- `affine_barrier_contains_A`, `affine_barrier_explicit_n3`, `affine_barrier_explicit_n4`: Proves $A \in V_{2n-2}(A)$ and gives explicit non-degenerate witnesses $A_3, A_4$ with full kernel-equals-zero linear-independence proofs of dimensions $4$ and $6$ (explaining structurally why 1-point affine-subspace methods such as `arXiv:2612.16495` cannot exceed $n^2 - 2n + 2$, i.e., `5` at $n = 3$ and `10` at $n = 4$).

### Module 2 — `AeternaM04V7/ChernSegre.lean`: Universal Chern–Segre Polar Degrees ($\forall m \in \mathbb{N}$)
Constructively defines the quotient Chern class recurrence $Q_m(i,j)$ and polar degree $\delta_{m,N}$ and proves:
- `Q_succ`: Master shift identity $Q_{m+1}(i,j) = \binom{m}{i}\binom{m}{j} + Q_m(i-1,j-1)$ for all $m, i, j$.
- `delta_m3_closed`: $\forall m \ge 2,\ \delta_{m,3} = m(m - 1)$.
- `delta_m4_closed`: $\forall m \ge 2,\ \delta_{m,4} = m(m - 1)^2$.
- `delta_m5_closed`: $\forall m \ge 3,\ 6\delta_{m,5} = 6m(m-1)^3 - m^2(m^2-1)$.
- Axiom-free kernel certificates (`does not depend on any axioms`):
  - `delta_3_5_cert`: $\delta_{3,5} = 12 < 24 = 3\cdot 2^3$ (Beauville cubic 3-fold $F_{5,3}$: $\overline{\mathrm{dc}}(F_{5,3}) \ge 4$).
  - `delta_4_5_cert`: $\delta_{4,5} = 68 < 108 = 4\cdot 3^3$ (Smooth quartic 3-fold $F_{5,4}$: $\overline{\mathrm{dc}}(F_{5,4}) \ge 5$).
  - `delta_10_16_cert`: $\delta_{10,16} = \mathbf{9{,}884{,}160} < 4\cdot 3^{14} = 19{,}131{,}876 < 126{,}572{,}160 = \delta_{11,16}$ (Fermat quartic $F_{16,4}$: $\overline{\mathrm{dc}}(F_{16,4}) \ge 11$, `2.66×` sharper than $\frac{15 \cdot 3}{4e} = 4.14$).
  - *Erratum note (caught by Lean 4 kernel):* Direct evaluation of the exact recurrence in Lean 4 proved $\delta_{10,16} = 9{,}884{,}160$ (matching `AETERNA_M04_V6_EXACT_CERTIFICATES.json`), correcting a `10,946,460` transcription typo in the v6.0 prose table while strengthening the separation margin.

### Module 3 — `AeternaM04V7/KoszulRankBridge.lean`: Modular-to-$\mathbb{Z}$ Infinite Descent & Bidirectional Separation
- `int_indep_of_mod_indep`: Proves by infinite descent that linear independence modulo any integer $p > 1$ (specifically Mersenne prime $M_{31} = 2^{31} - 1$) unconditionally implies linear independence over exact $\mathbb{Z}$.
- `modular_kernel_rank_upper_bound`: Certifies $\mathrm{rank} \le C - k$ from $k$ modularly independent exact-$\mathbb{Z}$ right-kernel vectors.
- `bidirectional_orbit_closure_incomparability` & `m04_n3_bidirectional_separation`: Combines the certified $K_4$ flattening gap ($950 \le \mathrm{rank}\,K_4(\mathrm{Det}_3)$ vs. $\mathrm{rank}\,K_4(\mathrm{Perm}_3) \le 934$) with $\overline{\mathrm{dc}}(\mathrm{Perm}_3) \ge 5 > 3$ to prove $\mathrm{Det}_3 \notin \overline{\mathrm{GL}_9 \cdot \mathrm{Perm}_3} \wedge \mathrm{Perm}_3 \notin \overline{\mathrm{GL}_9 \cdot \mathrm{Det}_3}$.

---

## 3. Explicit Scope Boundary
All 19 theorems in this repository are unconditionally machine-verified within their stated algebraic and geometric scope. Global super-polynomial separation ($\mathbf{VNP} \not\subseteq \mathbf{VP}$) and Boolean $\mathbf{P} \neq \mathbf{NP}$ remain open Millennium Prize problems.

## 4. License
Dual-licensed under **CC BY-NC-ND 4.0** and **AETERNA Proprietary Sovereign Research License (PSRL v2.0)** — see [`LICENSE`](LICENSE).

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# CPTP monotonicity selects the trace norm on traceless Hermitian matrices

DAG node `FQ-TRACE-NORM-FROM-CPTP-MONOTONICITY`.  AuthorityEffect: None.  No physical claim.

Statement (atlas/finite_quantum_mechanics/finite_quantum_mechanics.md, section 11.3).  For each
`n` let `N n` be a norm on the real vector space `Herm_0(n, ℂ)` of traceless Hermitian `n × n`
complex matrices.  If `N m (Φ X) ≤ N n X` for every CPTP map `Φ : M_n(ℂ) → M_m(ℂ)` and every
`X ∈ Herm_0(n, ℂ)`, then there is one constant `c > 0` with `N n X = c * ‖X‖₁` for every `n` and
every `X ∈ Herm_0(n, ℂ)`.  (For `n = 1` the space is `{0}` and the identity reads `0 = 0`.)

What is supplied and what is derived.

* Supplied (definition).  A channel `M_n(ℂ) → M_m(ℂ)` is given in Kraus (operator-sum) form,
  `Φ X = ∑ i, K i * X * (K i)ᴴ` with `∑ i, (K i)ᴴ * K i = 1` (`KrausChannel`).
* Derived.  Every Kraus-form map is trace preserving (`KrausChannel.trace_apply`), Hermiticity
  preserving (`KrausChannel.isHermitian_apply`) and completely positive
  (`KrausChannel.completelyPositive`, with complete positivity spelled out as positivity of the
  blockwise action `id_k ⊗ Φ` for every `k`).  So the class of maps quantified over in the
  hypothesis is contained in the CPTP maps, and the theorem proved here implies the one stated with
  the full CPTP class.  The converse inclusion (every CPTP map has a Kraus form, the Choi–Kraus
  theorem) is not needed and not used.
* Supplied (definition).  The trace norm of a Hermitian matrix is the sum of the absolute values of
  its eigenvalues, `traceNorm hX = ∑ i, |hX.eigenvalues i|`; the eigenvalues are those of
  Mathlib's spectral theorem for Hermitian matrices (`Matrix.IsHermitian.eigenvalues`).
* Derived.  `traceNorm_of_cptp_monotone`, the theorem.  For a nonzero `X ∈ Herm_0(n, ℂ)` with
  eigenvalues `λ k` and orthonormal eigenvectors `u k`, let `t = ∑_{λ k > 0} λ k = ‖X‖₁ / 2`.
  The two-outcome measurement `M_n → M_2` with Kraus operators `e (lab k) (u k)ᴴ` (outcome `0`
  for a positive eigenvalue, `1` otherwise) sends `X` to `t • diag(1, -1)`; the preparation
  `M_2 → M_n` with Kraus operators `√(|λ k| / t) • u k (e (lab k))ᴴ` sends `t • diag(1, -1)` back
  to `X`.  Monotonicity in both directions gives `N n X = N 2 (t • diag(1, -1)) = t * N 2 diag(1, -1)`,
  so `c = N 2 diag(1, -1) / 2`, which is positive because `N 2` is a norm and `diag(1, -1) ≠ 0`.
* Witnessed.  The kernel axioms of the main theorem are reported by `#print axioms` in the replay
  receipt (`evidence/lean_receipts/campaign_fq-trace-norm-from-cptp-monotonicity_lean_replay.json`).
-/

namespace TraceNormCptpMonotone

open Matrix Finset Kronecker
open scoped ComplexOrder

/-! ### Traceless Hermitian matrices and Kraus-form channels -/

/-- Membership in `Herm_0(n, ℂ)`: Hermitian and traceless. -/
def Herm0 {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  X.IsHermitian ∧ X.trace = 0

theorem herm0_zero {n : ℕ} : Herm0 (0 : Matrix (Fin n) (Fin n) ℂ) :=
  ⟨isHermitian_zero, by simp⟩

/-- A channel `M_n(ℂ) → M_m(ℂ)` in Kraus (operator-sum) form: finitely many operators
`K i : Matrix (Fin m) (Fin n) ℂ` with `∑ i, (K i)ᴴ * K i = 1`. -/
structure KrausChannel (n m : ℕ) where
  /-- Number of Kraus operators. -/
  k : ℕ
  /-- The Kraus operators. -/
  K : Fin k → Matrix (Fin m) (Fin n) ℂ
  /-- Trace preservation. -/
  sum_conjTranspose_mul : ∑ i, (K i)ᴴ * K i = 1

namespace KrausChannel

variable {n m : ℕ}

/-- The action `X ↦ ∑ i, K i * X * (K i)ᴴ`. -/
def apply (Φ : KrausChannel n m) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ i, Φ.K i * X * (Φ.K i)ᴴ

theorem trace_apply (Φ : KrausChannel n m) (X : Matrix (Fin n) (Fin n) ℂ) :
    (Φ.apply X).trace = X.trace := by
  unfold apply
  rw [trace_sum]
  rw [Finset.sum_congr rfl fun i _ => trace_mul_cycle (Φ.K i) X (Φ.K i)ᴴ, ← trace_sum,
    ← Finset.sum_mul, Φ.sum_conjTranspose_mul, one_mul]

theorem isHermitian_apply (Φ : KrausChannel n m) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) : (Φ.apply X).IsHermitian := by
  unfold apply
  show (∑ i, Φ.K i * X * (Φ.K i)ᴴ)ᴴ = _
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [conjTranspose_mul, hX.eq, Matrix.mul_assoc]

theorem herm0_apply (Φ : KrausChannel n m) {X : Matrix (Fin n) (Fin n) ℂ} (hX : Herm0 X) :
    Herm0 (Φ.apply X) :=
  ⟨Φ.isHermitian_apply hX.1, by rw [Φ.trace_apply, hX.2]⟩

/-- Blockwise action of a map on `k × k` block matrices with `n × n` blocks: `id_k ⊗ Φ`. -/
def amplify (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin m) (Fin m) ℂ) (k : ℕ)
    (Y : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ) : Matrix (Fin k × Fin m) (Fin k × Fin m) ℂ :=
  Matrix.of fun p q => Φ (Matrix.of fun i j => Y (p.1, i) (q.1, j)) p.2 q.2

/-- Complete positivity: every blockwise amplification sends positive semidefinite matrices to
positive semidefinite matrices. -/
def IsCompletelyPositive (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ (k : ℕ) (Y : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ), Y.PosSemidef → (amplify Φ k Y).PosSemidef

theorem amplify_apply (Φ : KrausChannel n m) (k : ℕ)
    (Y : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ) :
    amplify Φ.apply k Y =
      ∑ i, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Φ.K i) * Y *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Φ.K i)ᴴ := by
  ext ⟨a, r⟩ ⟨b, s⟩
  simp only [amplify, apply, of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_apply, conjTranspose_apply, kroneckerMap_apply, one_apply, Fintype.sum_prod_type,
    of_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, apply_ite (star : ℂ → ℂ), star_zero, mul_ite, mul_zero, Finset.sum_const_zero]

theorem completelyPositive (Φ : KrausChannel n m) : IsCompletelyPositive Φ.apply := by
  intro k Y hY
  rw [amplify_apply]
  exact posSemidef_sum _ fun i _ => hY.mul_mul_conjTranspose_same _

end KrausChannel

/-! ### Norm families on `Herm_0` -/

/-- A family of norms on the real vector spaces `Herm_0(n, ℂ)`, one for each `n`.  The function
`N n` is recorded on all of `M_n(ℂ)`; only its values on traceless Hermitian matrices are
constrained by the axioms, and only those values appear in the conclusion. -/
structure NormFamily where
  /-- The norm on `Herm_0(n, ℂ)`. -/
  N : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ → ℝ
  nonneg : ∀ n X, Herm0 X → 0 ≤ N n X
  eq_zero_iff : ∀ n X, Herm0 X → (N n X = 0 ↔ X = 0)
  smul : ∀ n (t : ℝ) X, Herm0 X → N n (t • X) = |t| * N n X
  add_le : ∀ n X Y, Herm0 X → Herm0 Y → N n (X + Y) ≤ N n X + N n Y

/-- Monotonicity under every Kraus-form channel between every pair of dimensions. -/
def NormFamily.CptpMonotone (𝒩 : NormFamily) : Prop :=
  ∀ (n m : ℕ) (Φ : KrausChannel n m) (X : Matrix (Fin n) (Fin n) ℂ), Herm0 X →
    𝒩.N m (Φ.apply X) ≤ 𝒩.N n X

theorem NormFamily.N_zero (𝒩 : NormFamily) (n : ℕ) : 𝒩.N n (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  have h := 𝒩.smul n 0 0 herm0_zero
  rwa [zero_smul, abs_zero, zero_mul] at h

/-- The trace norm of a Hermitian matrix: the sum of the absolute values of its eigenvalues. -/
noncomputable def traceNorm {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) : ℝ :=
  ∑ i, |hX.eigenvalues i|

theorem traceNorm_zero {n : ℕ} (h : (0 : Matrix (Fin n) (Fin n) ℂ).IsHermitian) :
    traceNorm h = 0 := by
  unfold traceNorm
  rw [h.eigenvalues_eq_zero_iff.mpr rfl]
  simp

/-! ### Rank-one algebra -/

section RankOne

variable {m n : ℕ}

/-- `(a b*) X (a b*)ᴴ = (b* X b) • (a a*)`. -/
theorem vecMulVec_star_mul_mul_conjTranspose (a : Fin m → ℂ) (b : Fin n → ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    vecMulVec a (star b) * X * (vecMulVec a (star b))ᴴ =
      (star b ⬝ᵥ (X *ᵥ b)) • vecMulVec a (star a) := by
  rw [conjTranspose_vecMulVec, star_star, vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    dotProduct_mulVec]

/-- `(a b*)ᴴ (a b*) = (a* a) • (b b*)`. -/
theorem conjTranspose_mul_self_vecMulVec_star (a : Fin m → ℂ) (b : Fin n → ℂ) :
    (vecMulVec a (star b))ᴴ * vecMulVec a (star b) = (star a ⬝ᵥ a) • vecMulVec b (star b) := by
  rw [conjTranspose_vecMulVec, star_star, vecMulVec_mul_vecMulVec, vecMulVec_smul]

theorem smul_mul_mul_conjTranspose_smul (c : ℂ) (M : Matrix (Fin m) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (c • M) * X * (c • M)ᴴ = (c * star c) • (M * X * Mᴴ) := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem conjTranspose_smul_mul_smul (c : ℂ) (M : Matrix (Fin m) (Fin n) ℂ) :
    (c • M)ᴴ * (c • M) = (star c * c) • (Mᴴ * M) := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Standard basis vector. -/
abbrev e {d : ℕ} (j : Fin d) : Fin d → ℂ := Pi.single j 1

theorem star_e {d : ℕ} (j : Fin d) : star (e j) = e j := by
  ext i
  simp only [Pi.star_apply, e, Pi.single_apply]
  split_ifs <;> simp

theorem star_e_dotProduct_e {d : ℕ} (j : Fin d) : star (e j) ⬝ᵥ e j = 1 := by
  simp [e]

theorem star_e_dotProduct_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    star (e j) ⬝ᵥ (M *ᵥ e j) = M j j := by
  simp [e]

/-- The rank-one projector `e j (e j)*`. -/
def P {d : ℕ} (j : Fin d) : Matrix (Fin d) (Fin d) ℂ := vecMulVec (e j) (e j)

theorem P_apply {d : ℕ} (j i i' : Fin d) : P j i i' = if i = j ∧ i' = j then 1 else 0 := by
  simp only [P, vecMulVec_apply, e, Pi.single_apply]
  split_ifs <;> simp_all

end RankOne

/-! ### The two-dimensional target `diag(1, -1)` -/

/-- `diag(1, -1) = P 0 - P 1`. -/
def sz : Matrix (Fin 2) (Fin 2) ℂ := P 0 - P 1

theorem P_zero_add_P_one : P (0 : Fin 2) + P 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P_apply, one_apply]

theorem sz_zero_zero : sz 0 0 = 1 := by simp [sz, P_apply]

theorem sz_one_one : sz 1 1 = -1 := by simp [sz, P_apply]

theorem sz_isHermitian : sz.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sz, P_apply]

theorem sz_trace : sz.trace = 0 := by
  simp [trace, sz, P_apply]

theorem herm0_sz : Herm0 sz := ⟨sz_isHermitian, sz_trace⟩

theorem sz_ne_zero : sz ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  rw [sz_zero_zero] at this
  simp at this

theorem herm0_coe_smul_sz (t : ℝ) : Herm0 ((t : ℂ) • sz) := by
  refine ⟨?_, by rw [trace_smul, sz_trace, smul_zero]⟩
  show ((t : ℂ) • sz)ᴴ = (t : ℂ) • sz
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, sz_isHermitian.eq]

/-! ### Spectral data of a Hermitian matrix -/

section Spectral

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)

/-- The `k`-th orthonormal eigenvector, as a function. -/
noncomputable def u (k : Fin n) : Fin n → ℂ := ⇑(hA.eigenvectorBasis k)

/-- The rank-one projector onto the `k`-th eigenvector. -/
noncomputable def Q (k : Fin n) : Matrix (Fin n) (Fin n) ℂ := vecMulVec (u hA k) (star (u hA k))

theorem eigenvectorUnitary_apply_eq (i k : Fin n) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k = u hA k i := rfl

/-- Resolution of the identity: `∑ k, u k (u k)* = 1`. -/
theorem sum_Q : ∑ k, Q hA k = 1 := by
  have hU : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  ext i j
  have h := congrFun (congrFun hU i) j
  simp only [mul_apply, star_eq_conjTranspose, conjTranspose_apply, eigenvectorUnitary_apply_eq]
    at h
  simpa [Matrix.sum_apply, Q, vecMulVec_apply] using h

/-- Orthonormality: `(u k)* (u k) = 1`. -/
theorem star_u_dotProduct_u (k : Fin n) : star (u hA k) ⬝ᵥ u hA k = 1 := by
  have hU : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
  have h := congrFun (congrFun hU k) k
  simp only [mul_apply, star_eq_conjTranspose, conjTranspose_apply, eigenvectorUnitary_apply_eq,
    one_apply_eq] at h
  simpa [dotProduct] using h

/-- Spectral decomposition: `A = ∑ k, λ k • u k (u k)*`. -/
theorem sum_eigenvalues_smul_Q : ∑ k, (hA.eigenvalues k : ℂ) • Q hA k = A := by
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  ext i j
  rw [Matrix.sum_apply]
  conv_rhs => rw [hs]
  simp only [mul_apply, star_eq_conjTranspose, conjTranspose_apply, eigenvectorUnitary_apply_eq, Q,
    vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Function.comp_apply, Pi.star_apply, RCLike.ofReal, Complex.coe_algebraMap]
  ring

/-- Expectation in the `k`-th eigenvector: `(u k)* A (u k) = λ k`. -/
theorem star_u_dotProduct_mulVec (k : Fin n) :
    star (u hA k) ⬝ᵥ (A *ᵥ u hA k) = (hA.eigenvalues k : ℂ) := by
  have h := hA.mulVec_eigenvectorBasis k
  change A *ᵥ u hA k = hA.eigenvalues k • u hA k at h
  rw [h, dotProduct_smul, star_u_dotProduct_u, Complex.real_smul, mul_one]

/-- Sum of the eigenvalues of a traceless Hermitian matrix. -/
theorem sum_eigenvalues_eq_zero (htr : A.trace = 0) : ∑ k, hA.eigenvalues k = 0 := by
  have h := hA.trace_eq_sum_eigenvalues
  rw [htr] at h
  have h' : ((∑ k, hA.eigenvalues k : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sum]
    exact h.symm
  exact_mod_cast h'

/-- Outcome label of the `k`-th eigenvector: `0` for a positive eigenvalue, `1` otherwise. -/
noncomputable def lab (k : Fin n) : Fin 2 := if 0 < hA.eigenvalues k then 0 else 1

/-- Positive part of the `k`-th eigenvalue. -/
noncomputable def pos (k : Fin n) : ℝ := if 0 < hA.eigenvalues k then hA.eigenvalues k else 0

/-- Negative part of the `k`-th eigenvalue. -/
noncomputable def neg (k : Fin n) : ℝ := if 0 < hA.eigenvalues k then 0 else -hA.eigenvalues k

/-- Half the trace norm: the sum of the positive eigenvalues. -/
noncomputable def tpos : ℝ := ∑ k, pos hA k

theorem pos_nonneg (k : Fin n) : 0 ≤ pos hA k := by
  unfold pos; split_ifs with h <;> linarith

theorem neg_nonneg (k : Fin n) : 0 ≤ neg hA k := by
  unfold neg; split_ifs with h <;> linarith

theorem eigenvalues_eq_pos_sub_neg (k : Fin n) : hA.eigenvalues k = pos hA k - neg hA k := by
  unfold pos neg; split_ifs <;> ring

theorem abs_eigenvalues_eq_pos_add_neg (k : Fin n) : |hA.eigenvalues k| = pos hA k + neg hA k := by
  unfold pos neg
  split_ifs with h
  · rw [abs_of_pos h, add_zero]
  · rw [abs_of_nonpos (not_lt.mp h), zero_add]

theorem sum_neg_eq_tpos (htr : A.trace = 0) : ∑ k, neg hA k = tpos hA := by
  have h := sum_eigenvalues_eq_zero hA htr
  simp only [eigenvalues_eq_pos_sub_neg hA, Finset.sum_sub_distrib] at h
  unfold tpos
  linarith

theorem traceNorm_eq_two_tpos (htr : A.trace = 0) : traceNorm hA = 2 * tpos hA := by
  unfold traceNorm
  simp only [abs_eigenvalues_eq_pos_add_neg hA, Finset.sum_add_distrib, sum_neg_eq_tpos hA htr]
  unfold tpos
  ring

theorem tpos_nonneg : 0 ≤ tpos hA := Finset.sum_nonneg fun k _ => pos_nonneg hA k

theorem tpos_pos (htr : A.trace = 0) (hA0 : A ≠ 0) : 0 < tpos hA := by
  refine lt_of_le_of_ne (tpos_nonneg hA) fun h0 => hA0 ?_
  have hpos : ∀ k, pos hA k = 0 := fun k =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => pos_nonneg hA k).mp h0.symm k (Finset.mem_univ k)
  have hneg : ∀ k, neg hA k = 0 := fun k =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => neg_nonneg hA k).mp
      ((sum_neg_eq_tpos hA htr).trans h0.symm) k (Finset.mem_univ k)
  refine hA.eigenvalues_eq_zero_iff.mp (funext fun k => ?_)
  rw [eigenvalues_eq_pos_sub_neg hA k, hpos k, hneg k, sub_zero, Pi.zero_apply]

/-! ### The measurement channel `M_n → M_2` -/

/-- Two-outcome measurement along the eigenbasis of `A`: Kraus operators `e (lab k) (u k)*`. -/
noncomputable def measure : KrausChannel n 2 where
  k := n
  K := fun k => vecMulVec (e (lab hA k)) (star (u hA k))
  sum_conjTranspose_mul := by
    simp_rw [conjTranspose_mul_self_vecMulVec_star, star_e_dotProduct_e, one_smul]
    exact sum_Q hA

theorem eigenvalues_smul_P_lab (k : Fin n) :
    (hA.eigenvalues k : ℂ) • P (lab hA k) = (pos hA k : ℂ) • P 0 - (neg hA k : ℂ) • P 1 := by
  unfold lab pos neg
  split_ifs with h
  · simp
  · simp

theorem measure_apply (htr : A.trace = 0) : (measure hA).apply A = (tpos hA : ℂ) • sz := by
  unfold KrausChannel.apply measure
  simp only
  have h1 : ∀ k, vecMulVec (e (lab hA k)) (star (u hA k)) * A *
      (vecMulVec (e (lab hA k)) (star (u hA k)))ᴴ = (hA.eigenvalues k : ℂ) • P (lab hA k) := by
    intro k
    rw [vecMulVec_star_mul_mul_conjTranspose, star_u_dotProduct_mulVec, P, star_e]
  simp_rw [h1, eigenvalues_smul_P_lab hA, Finset.sum_sub_distrib, ← Finset.sum_smul,
    ← Complex.ofReal_sum, sum_neg_eq_tpos hA htr]
  rw [sz, smul_sub]
  rfl

/-! ### The preparation channel `M_2 → M_n` -/

/-- Preparation of `A` from `diag(1, -1)`: Kraus operators `√(|λ k| / t) • u k (e (lab k))*`,
where `t = tpos hA > 0` and `A` is traceless. -/
noncomputable def prepare (htr : A.trace = 0) (ht : 0 < tpos hA) : KrausChannel 2 n where
  k := n
  K := fun k => ((Real.sqrt (|hA.eigenvalues k| / tpos hA) : ℝ) : ℂ) •
    vecMulVec (u hA k) (star (e (lab hA k)))
  sum_conjTranspose_mul := by
    have h1 : ∀ k, (((Real.sqrt (|hA.eigenvalues k| / tpos hA) : ℝ) : ℂ) •
        vecMulVec (u hA k) (star (e (lab hA k))))ᴴ *
        (((Real.sqrt (|hA.eigenvalues k| / tpos hA) : ℝ) : ℂ) •
        vecMulVec (u hA k) (star (e (lab hA k)))) =
        ((|hA.eigenvalues k| / tpos hA : ℝ) : ℂ) • P (lab hA k) := by
      intro k
      rw [conjTranspose_smul_mul_smul, conjTranspose_mul_self_vecMulVec_star,
        star_u_dotProduct_u, one_smul, star_e, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (abs_nonneg _) ht.le)]
      rfl
    have h2 : ∀ k, ((|hA.eigenvalues k| / tpos hA : ℝ) : ℂ) • P (lab hA k) =
        ((pos hA k / tpos hA : ℝ) : ℂ) • P 0 + ((neg hA k / tpos hA : ℝ) : ℂ) • P 1 := by
      intro k
      unfold lab pos neg
      split_ifs with h
      · simp [abs_of_pos h]
      · simp [abs_of_nonpos (not_lt.mp h)]
    simp_rw [h1, h2, Finset.sum_add_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum,
      ← Finset.sum_div, sum_neg_eq_tpos hA htr]
    show ((tpos hA / tpos hA : ℝ) : ℂ) • P 0 + ((tpos hA / tpos hA : ℝ) : ℂ) • P 1 = 1
    rw [div_self ht.ne', Complex.ofReal_one, one_smul, one_smul, P_zero_add_P_one]

theorem prepare_apply (htr : A.trace = 0) (ht : 0 < tpos hA) :
    (prepare hA htr ht).apply ((tpos hA : ℂ) • sz) = A := by
  unfold KrausChannel.apply prepare
  simp only
  have h1 : ∀ k, (((Real.sqrt (|hA.eigenvalues k| / tpos hA) : ℝ) : ℂ) •
      vecMulVec (u hA k) (star (e (lab hA k)))) * ((tpos hA : ℂ) • sz) *
      (((Real.sqrt (|hA.eigenvalues k| / tpos hA) : ℝ) : ℂ) •
      vecMulVec (u hA k) (star (e (lab hA k))))ᴴ = (hA.eigenvalues k : ℂ) • Q hA k := by
    intro k
    rw [smul_mul_mul_conjTranspose_smul, vecMulVec_star_mul_mul_conjTranspose,
      star_e_dotProduct_mulVec, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg (abs_nonneg _) ht.le), smul_smul, Matrix.smul_apply, smul_eq_mul]
    unfold Q
    congr 1
    unfold lab
    split_ifs with h
    · rw [sz_zero_zero, abs_of_pos h]
      push_cast
      field_simp
    · rw [sz_one_one, abs_of_nonpos (not_lt.mp h)]
      push_cast
      field_simp
  simp_rw [h1]
  exact sum_eigenvalues_smul_Q hA

end Spectral

/-! ### The theorem -/

theorem NormFamily.eq_of_cptp_monotone (𝒩 : NormFamily) (h : 𝒩.CptpMonotone) {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : Herm0 X) :
    𝒩.N n X = 𝒩.N 2 sz / 2 * traceNorm hX.1 := by
  by_cases hX0 : X = 0
  · subst hX0
    rw [𝒩.N_zero, traceNorm_zero, mul_zero]
  · have ht : 0 < tpos hX.1 := tpos_pos hX.1 hX.2 hX0
    have h1 : 𝒩.N 2 ((tpos hX.1 : ℂ) • sz) ≤ 𝒩.N n X := by
      have := h n 2 (measure hX.1) X hX
      rwa [measure_apply hX.1 hX.2] at this
    have h2 : 𝒩.N n X ≤ 𝒩.N 2 ((tpos hX.1 : ℂ) • sz) := by
      have := h 2 n (prepare hX.1 hX.2 ht) ((tpos hX.1 : ℂ) • sz) (herm0_coe_smul_sz _)
      rwa [prepare_apply hX.1 hX.2 ht] at this
    have h3 : 𝒩.N 2 ((tpos hX.1 : ℂ) • sz) = tpos hX.1 * 𝒩.N 2 sz := by
      have e : (tpos hX.1 : ℂ) • sz = tpos hX.1 • sz :=
        (RCLike.real_smul_eq_coe_smul (K := ℂ) (tpos hX.1) sz).symm
      rw [e, 𝒩.smul 2 _ sz herm0_sz, abs_of_pos ht]
    rw [traceNorm_eq_two_tpos hX.1 hX.2, le_antisymm h2 h1, h3]
    ring

/-- **CPTP monotonicity selects the trace norm.**  If a family of norms `N n` on `Herm_0(n, ℂ)` is
monotone under every Kraus-form channel `M_n(ℂ) → M_m(ℂ)`, then there is one `c > 0` with
`N n X = c * ‖X‖₁` for every `n` and every traceless Hermitian `X`. -/
theorem traceNorm_of_cptp_monotone (𝒩 : NormFamily) (h : 𝒩.CptpMonotone) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) (hX : Herm0 X),
      𝒩.N n X = c * traceNorm hX.1 := by
  refine ⟨𝒩.N 2 sz / 2, ?_, fun n X hX => 𝒩.eq_of_cptp_monotone h hX⟩
  have h0 := 𝒩.nonneg 2 sz herm0_sz
  have hne : 𝒩.N 2 sz ≠ 0 := fun h => sz_ne_zero ((𝒩.eq_zero_iff 2 sz herm0_sz).1 h)
  have := lt_of_le_of_ne h0 (Ne.symm hne)
  linarith

/-- The constant is forced: `c = N 2 diag(1, -1) / 2`, since `‖diag(1, -1)‖₁ = 2`. -/
theorem traceNorm_sz : traceNorm sz_isHermitian = 2 := by
  have htr := sum_eigenvalues_eq_zero sz_isHermitian sz_trace
  have hdet := sz_isHermitian.det_eq_prod_eigenvalues
  have h01 : sz 0 1 = 0 := by simp [sz, P_apply]
  have h10 : sz 1 0 = 0 := by simp [sz, P_apply]
  rw [Fin.prod_univ_two, Matrix.det_fin_two, sz_zero_zero, sz_one_one, h01, h10] at hdet
  rw [Fin.sum_univ_two] at htr
  have hprod : sz_isHermitian.eigenvalues 0 * sz_isHermitian.eigenvalues 1 = -1 := by
    have h2 : ((sz_isHermitian.eigenvalues 0 : ℝ) : ℂ) * (sz_isHermitian.eigenvalues 1 : ℝ) = -1 := by
      have h := hdet.symm
      norm_num at h
      exact h
    exact_mod_cast h2
  unfold traceNorm
  rw [Fin.sum_univ_two]
  have hb : sz_isHermitian.eigenvalues 1 = -sz_isHermitian.eigenvalues 0 := by linarith
  rw [hb] at hprod ⊢
  have ha : |sz_isHermitian.eigenvalues 0| * |sz_isHermitian.eigenvalues 0| = 1 := by
    rw [abs_mul_abs_self]; linarith
  have h1 : |sz_isHermitian.eigenvalues 0| = 1 := by
    rcases mul_self_eq_one_iff.mp ha with h | h
    · exact h
    · linarith [abs_nonneg (sz_isHermitian.eigenvalues 0)]
  rw [abs_neg, h1]
  norm_num

end TraceNormCptpMonotone

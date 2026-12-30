import Gln.ForMathlib.LinearAlgebra.MatrixPolynomial

open NormedSpace Finset
open scoped Nat

namespace NormedSpace

variable (𝕜 : Type*) {𝔸 : Type*} [Field 𝕜] [CharZero 𝕜] [Ring 𝔸] [Algebra 𝕜 𝔸]
  [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] {a : 𝔸}

theorem exp_eq_sum_range_of_pow_eq_zero {m : ℕ} (ha : a ^ m = 0) :
    exp a = ∑ k ∈ range m, (k ! : 𝕜)⁻¹ • a ^ k := by
  rw [exp_eq_tsum 𝕜]
  exact tsum_eq_sum fun (k : ℕ) hk ↦ by
    rw [pow_eq_zero_of_le (by simpa using hk) ha, smul_zero]

theorem hasSum_exp_of_isUnit {A : 𝔸} (unit : IsUnit (exp A)) :
    HasSum (fun k : ℕ ↦ (k ! : 𝕜)⁻¹ • A ^ k) (exp A) := by
  rw [exp_eq_tsum 𝕜] at unit ⊢
  refine Summable.hasSum (by_contra fun diverges ↦ diverges ?_)
  have : Subsingleton 𝔸 := subsingleton_of_zero_eq_one <| by
    simpa [tsum_eq_zero_of_not_summable diverges] using unit
  simp [Subsingleton.elim _ (0 : 𝔸)]

end NormedSpace

namespace Matrix

variable {𝕜 ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section Convergent

variable [NontriviallyNormedField 𝕜] [CharZero 𝕜] {A : Matrix ι ι 𝕜} {v : ι → 𝕜}
  {W : Submodule 𝕜 (ι → 𝕜)} (unit : IsUnit (exp A))
include unit

theorem hasSum_exp_mulVec (v : ι → 𝕜) :
    HasSum (fun k : ℕ ↦ (k ! : 𝕜)⁻¹ • A ^ k *ᵥ v) (exp A *ᵥ v) := by
  simpa [mulVec.addMonoidHomLeft, Function.comp_def, smul_mulVec] using
    (hasSum_exp_of_isUnit 𝕜 unit).map (mulVec.addMonoidHomLeft v)
      (continuous_id.matrix_mulVec continuous_const)

theorem exp_mulVec_eq_smul_of_isUnit {c : 𝕜} (unit' : IsUnit (exp c)) (eigen : A *ᵥ v = c • v) :
    exp A *ᵥ v = exp c • v := by
  have powers (k : ℕ) : A ^ k *ᵥ v = c ^ k • v := by
    simpa using aeval_mulVec_eq_eval_smul eigen (.X ^ k)
  refine (hasSum_exp_mulVec unit v).unique ?_
  simpa [powers, smul_smul] using (hasSum_exp_of_isUnit 𝕜 unit').smul_const v

variable [CompleteSpace 𝕜]

theorem exp_mulVec_sub_sum_mem (stable : ∀ w ∈ W, A *ᵥ w ∈ W) {m : ℕ} (mem : A ^ m *ᵥ v ∈ W) :
    exp A *ᵥ v - ∑ k ∈ range m, (k ! : 𝕜)⁻¹ • A ^ k *ᵥ v ∈ W := by
  have pow_mem (k : ℕ) : A ^ (k + m) *ᵥ v ∈ W := by
    induction k with
    | zero => simpa using mem
    | succ k ih => simpa [add_right_comm k 1, pow_succ' A (k + m)] using stable _ ih
  rw [← ((hasSum_nat_add_iff' m).2 (hasSum_exp_mulVec unit v)).tsum_eq]
  exact tsum_mem W.isClosed_of_finiteDimensional fun k ↦ W.smul_mem _ (pow_mem k)

theorem exp_mulVec_sub_self_mem_of_mulVec_mem (stable : ∀ w ∈ W, A *ᵥ w ∈ W) (hv : A *ᵥ v ∈ W) :
    exp A *ᵥ v - v ∈ W := by
  simpa using exp_mulVec_sub_sum_mem unit stable (m := 1) (by simpa using hv)

theorem exp_mulVec_eq_sum {m : ℕ} (killed : A ^ m *ᵥ v = 0) :
    exp A *ᵥ v = ∑ k ∈ range m, (k ! : 𝕜)⁻¹ • A ^ k *ᵥ v :=
  sub_eq_zero.1 <| exp_mulVec_sub_sum_mem (W := ⊥) unit (by simp) killed

end Convergent

variable [RCLike 𝕜] {A : Matrix ι ι 𝕜}

theorem mul_exp_eq_exp_mul {B : Matrix κ κ 𝕜} {X : Matrix κ ι 𝕜} (intertwines : X * A = B * X) :
    X * exp A = exp B * X := by
  have left := (hasSum_exp_of_isUnit 𝕜 (isUnit_exp A)).map (addMonoidHomMulLeft X)
    (continuous_const.matrix_mul continuous_id)
  have right := (hasSum_exp_of_isUnit 𝕜 (isUnit_exp B)).map (addMonoidHomMulRight X)
    (continuous_id.matrix_mul continuous_const)
  exact left.unique
    (right.congr_fun fun k ↦ by simp [pow_mul_eq_mul_pow_of_mul_eq_mul intertwines.symm])

theorem exp_mulVec_eq_smul {v : ι → 𝕜} {c : 𝕜} (eigen : A *ᵥ v = c • v) :
    exp A *ᵥ v = exp c • v :=
  exp_mulVec_eq_smul_of_isUnit (isUnit_exp A) (NormedSpace.isUnit_exp c) eigen

open scoped Norms.Operator in
theorem exp_mul_map_eq_map_exp_mulVec_mul (f : (ι → 𝕜) →ₗ[𝕜] Matrix κ κ 𝕜) {B : Matrix κ κ 𝕜}
    {W : Submodule 𝕜 (ι → 𝕜)} (stable : ∀ w ∈ W, A *ᵥ w ∈ W)
    (intertwines : ∀ w ∈ W, f (A *ᵥ w) = B * f w - f w * B) {v : ι → 𝕜} (hv : v ∈ W) :
    exp B * f v = f (exp A *ᵥ v) * exp B := by
  let u (t : 𝕜) := exp (t • A) *ᵥ v
  have mem (t : 𝕜) : u t ∈ W := by
    have stable' (w) (hw : w ∈ W) : (t • A) *ᵥ w ∈ W := by
      simpa [smul_mulVec] using W.smul_mem t (stable w hw)
    simpa using exp_mulVec_sub_sum_mem (isUnit_exp (t • A)) stable' (m := 0) (v := v) (by simpa)
  have velocity (t : 𝕜) : HasDerivAt (fun t ↦ f (u t)) (B * f (u t) - f (u t) * B) t := by
    let g : Matrix ι ι 𝕜 →ₗ[𝕜] Matrix κ κ 𝕜 := f ∘ₗ (mulVecBilin 𝕜 𝕜).flip v
    rw [← intertwines _ (mem t), mulVec_mulVec]
    exact g.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
  have constant (t : 𝕜) : HasDerivAt (fun t ↦ exp (t • -B) * f (u t) * exp (t • B)) 0 t :=
    (((hasDerivAt_exp_smul_const (-B) t).fun_mul (velocity t)).fun_mul
      (hasDerivAt_exp_smul_const' B t)).congr_deriv (by noncomm_ring)
  have conj : f v = exp (-B) * f (exp A *ᵥ v) * exp B := by
    simpa [u] using is_const_of_deriv_eq_zero (fun t ↦ (constant t).differentiableAt)
      (fun t ↦ (constant t).deriv) 0 1
  rw [conj, ← mul_assoc, ← mul_assoc, ← exp_add_of_commute _ _ (Commute.refl B).neg_right]
  simp

end Matrix

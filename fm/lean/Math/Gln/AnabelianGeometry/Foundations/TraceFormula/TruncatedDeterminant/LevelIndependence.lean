import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TruncatedDeterminant.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

theorem truncDet_level_indep : TruncatedDetQuotientLevel := by
  intro k V _ _ _ W W' _ _ hWW M β B B' hβ hB hB'
  unfold truncatedDeterminant
  set b := Module.finBasis k (V ⧸ W)
  set b' := Module.finBasis k (V ⧸ W')
  let π : (V ⧸ W') →ₗ[k] (V ⧸ W) := Submodule.factor hWW
  have hπ : ∀ v : V, π (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := fun v => rfl
  have hker : ∀ i ∈ Finset.Icc 1 M, W ≤ LinearMap.ker (B' i ∘ₗ W'.mkQ) := by
    intro i hi w hw
    rw [Finset.mem_Icc] at hi
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, hB']
    exact (Submodule.Quotient.mk_eq_zero _).2 (hβ i hi.1 hi.2 w hw)
  classical
  let Bt : ℕ → (V ⧸ W) →ₗ[k] (V ⧸ W') := fun i =>
    if h : i ∈ Finset.Icc 1 M then W.liftQ (B' i ∘ₗ W'.mkQ) (hker i h) else 0
  have h1 : ∀ i ∈ Finset.Icc 1 M, B' i = Bt i ∘ₗ π := by
    intro i hi
    apply Submodule.linearMap_qext
    ext v
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, hπ, Bt, dif_pos hi,
      Submodule.liftQ_apply]
  have h2 : ∀ i ∈ Finset.Icc 1 M, B i = π ∘ₗ Bt i := by
    intro i hi
    apply Submodule.linearMap_qext
    ext v
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Bt, dif_pos hi,
      Submodule.liftQ_apply, hB, hB', hπ]
  have e1 : ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • (LinearMap.toMatrix b' b' (B' i)).map C =
      (∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • (LinearMap.toMatrix b b' (Bt i)).map C) *
        (LinearMap.toMatrix b' b π).map C := by
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h1 i hi, LinearMap.toMatrix_comp b' b b', Matrix.map_mul, Matrix.smul_mul]
  have e2 : ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • (LinearMap.toMatrix b b (B i)).map C =
      (LinearMap.toMatrix b' b π).map C *
        (∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) • (LinearMap.toMatrix b b' (Bt i)).map C) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h2 i hi, LinearMap.toMatrix_comp b b' b, Matrix.map_mul, Matrix.mul_smul]
  rw [e1, e2, Matrix.det_one_add_mul_comm]

end G
end PadicSections

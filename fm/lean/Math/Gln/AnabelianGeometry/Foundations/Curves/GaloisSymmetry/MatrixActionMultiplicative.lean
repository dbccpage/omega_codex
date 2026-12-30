import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.MatrixAction

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {W : Type} [CommRing W] {pW : W} {Sg : Type} (Mt : Model W pW Sg) (κ : ℕ)
  {G : Type} [Group G] [Fintype G] (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[PowerQuotientRing W pW κ] Mt.A κ))

theorem modelMonoidAlgebraAction_mul (Φ Ψ : MonoidAlgebra W G) (a : Mt.A κ) :
    ModelMonoidAlgebraAction Mt κ ac (Φ * Ψ) a = ModelMonoidAlgebraAction Mt κ ac Φ (ModelMonoidAlgebraAction Mt κ ac Ψ a) := by
  induction Φ using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, modelMonoidAlgebraAction_zero, modelMonoidAlgebraAction_zero]
  | add Φ1 Φ2 h1 h2 => rw [add_mul, modelMonoidAlgebraAction_add, modelMonoidAlgebraAction_add, h1, h2]
  | single g w =>
    induction Ψ using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, modelMonoidAlgebraAction_zero, modelMonoidAlgebraAction_apply_zero]
    | add Ψ1 Ψ2 h1 h2 => rw [mul_add, modelMonoidAlgebraAction_add, modelMonoidAlgebraAction_add, h1, h2, modelMonoidAlgebraAction_apply_add]
    | single h v =>
      rw [MonoidAlgebra.single_mul_single, modelMonoidAlgebraAction_single, modelMonoidAlgebraAction_single, modelMonoidAlgebraAction_single,
        map_smul, (ac κ).map_mul g h, LinearEquiv.mul_apply, map_mul (Ideal.Quotient.mk _), mul_smul]

theorem modelSumAction_eq_monoidAlgebraAction {n : ℕ} (i : G → Fin n → W) (x : Mt.A κ) (c : Fin n) :
    modelSumAction Mt κ ac i x c = ModelMonoidAlgebraAction Mt κ ac (monoidAlgebraVector i c) x := by
  unfold modelSumAction monoidAlgebraVector
  show _ = ModelMonoidAlgebraActionHom Mt κ ac x (∑ g, MonoidAlgebra.single g (i g c))
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact (modelMonoidAlgebraAction_single Mt κ ac g (i g c) x).symm

theorem matrixAction_modelSumAction_key {n : ℕ} (ph : Matrix (Fin n) (Fin n) (MonoidAlgebra W G)) (i : G → Fin n → W)
    (x : Mt.A κ) (c : Fin n) :
    phM Mt κ ac ph (modelSumAction Mt κ ac i x) c = ModelMonoidAlgebraAction Mt κ ac ((ph.mulVec (monoidAlgebraVector i)) c) x := by
  rw [Matrix.mulVec, dotProduct]
  show ∑ d, ModelMonoidAlgebraAction Mt κ ac (ph c d) (modelSumAction Mt κ ac i x d) = ModelMonoidAlgebraActionHom Mt κ ac x (∑ d, ph c d * monoidAlgebraVector i d)
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [modelSumAction_eq_monoidAlgebraAction]
  exact (modelMonoidAlgebraAction_mul Mt κ ac _ _ x).symm

theorem monoidAlgebra_matrix_action_add {n : ℕ} (ph : Matrix (Fin n) (Fin n) (MonoidAlgebra W G)) (m m' : Fin n → Mt.A κ) :
    phM Mt κ ac ph (m + m') = phM Mt κ ac ph m + phM Mt κ ac ph m' := by
  funext c
  show ∑ d, ModelMonoidAlgebraAction Mt κ ac (ph c d) (m d + m' d) =
    ∑ d, ModelMonoidAlgebraAction Mt κ ac (ph c d) (m d) + ∑ d, ModelMonoidAlgebraAction Mt κ ac (ph c d) (m' d)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact modelMonoidAlgebraAction_apply_add Mt κ ac _ _ _

theorem monoidAlgebra_matrix_action_zero {n : ℕ} (ph : Matrix (Fin n) (Fin n) (MonoidAlgebra W G)) :
    phM Mt κ ac ph 0 = 0 := by
  funext c
  show ∑ d, ModelMonoidAlgebraAction Mt κ ac (ph c d) 0 = 0
  simp [modelMonoidAlgebraAction_apply_zero]

end

end Hzk
end G
end PadicSections

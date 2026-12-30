import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.LinearFormProduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.RatioField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PointsSpecialisationsForms MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem crv_linear_image_of_trdeg_le_one {CC : Type} [Field CC] [Algebra ℂ_[p] CC] {d δ : ℕ} (θ : Fin (d + 1) → CC)
    (hθ : AlgebraicIndependent ℂ_[p] θ) (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ_[p])
    (hAB : A * B = 1) (hBA : B * A = 1) (U : Fin δ → Fin (d + 1) → CC) (hU0 : ∀ a, U a 0 = 1)
    (hinj : Function.Injective U)
    (hθY : ∀ a, ∑ l, θ l * ∑ m, algebraMap ℂ_[p] CC (B l m) * U a m = 0)
    (hco : ∀ mm, coeff mm (∏ a, ∑ j, C (U a j) * X j : MvPolynomial (Fin (d + 1)) CC) ∈
      IntermediateField.adjoin ℂ_[p] (Set.range θ))
    (htr : ∀ a, Algebra.trdeg ℂ_[p] (L0.Rat p (U a)) ≤ 1) :
    IsGenericHyperplaneSection p θ (fun a l => ∑ m, algebraMap ℂ_[p] CC (B l m) * U a m) := by
  have hAB' : A.map (algebraMap ℂ_[p] CC) * B.map (algebraMap ℂ_[p] CC) = 1 := by
    rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _)]
  have back : ∀ a, (A.map (algebraMap ℂ_[p] CC)).mulVec (fun l => ∑ m, algebraMap ℂ_[p] CC (B l m) * U a m) =
      U a := fun a => by
    change (A.map _).mulVec ((B.map (algebraMap ℂ_[p] CC)).mulVec (U a)) = _
    rw [Matrix.mulVec_mulVec, hAB', Matrix.one_mulVec]
  have hne : ∀ a, (fun l => ∑ m, algebraMap ℂ_[p] CC (B l m) * U a m) ≠ 0 := fun a h => by
    have := congrFun (back a) 0
    rw [h, Matrix.mulVec_zero, hU0] at this
    exact zero_ne_one this
  refine ⟨hθ, fun a => ⟨hne a, hθY a, lr_card_one ?_ (lr_trdeg_ne θ hθ _ (hne a) (hθY a))⟩, fun a a' la h => ?_,
    exists_chowForm_chAt_eq_C_mul θ _ (lr_subst _ U B hco)⟩
  · rw [lr_rat_mv A B hAB hBA]; exact htr a
  · have h1 := congrArg (A.map (algebraMap ℂ_[p] CC)).mulVec h
    rw [Matrix.mulVec_smul, back, back] at h1
    have h2 := congrFun h1 0
    rw [Pi.smul_apply, hU0, hU0, smul_eq_mul, mul_one] at h2
    exact hinj (by rw [h1, ← h2, one_smul])

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lr

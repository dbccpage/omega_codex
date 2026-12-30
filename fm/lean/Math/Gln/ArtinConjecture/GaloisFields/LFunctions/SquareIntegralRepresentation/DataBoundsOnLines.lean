import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.OneTermMeanIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false

section world
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form)
  (η : Fin h → ℝ → ℂ) (j : ℤ) (e₄ : ℝ)

theorem Θ_off (y' : ℝ) (u : ℂ) (t : LineParameters h) (p : B.P) (hp : pl p ∈ W.S) : ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t p = 0 := by
  rw [Θ_apply, Θφ_apply, Θψ_apply, az_apply_eq_sum_conj_off_dt]
  have h1 : W.φ p = 0 := by unfold TowerWithFamilies.φ off; rw [if_pos hp]
  have h2 : ∀ a, off W.S (dt B (ψ a)) (bar p) = 0 := fun a => by
    unfold off; rw [if_pos (by rw [ArtinGaloisProofs.A6Flat.place_bar₂]; exact hp)]
  simp [h1, h2]

theorem b1_apply (y' : ℝ) (u u' : ℂ) (l₁ l₂ : ℂ) (t : LineParameters h × LineParameters h) (p : B.P) :
    b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') l₁ l₂ t p =
      l₁ * ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1 p + l₂ * conj (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2 (bar p)) := rfl

theorem b1_off (y' : ℝ) (u u' : ℂ) (l₁ l₂ : ℂ) (t : LineParameters h × LineParameters h) (p : B.P) (hp : pl p ∈ W.S) :
    b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') l₁ l₂ t p = 0 := by
  rw [b1_apply, Θ_off W i ψ y' u _ p hp, Θ_off W i ψ y' u' _ (bar p) (by rw [ArtinGaloisProofs.A6Flat.place_bar₂]; exact hp)]
  simp

theorem b1_le (hn : ∀ p : B.P, 2 ≤ nm p) (hι : 0 ≤ W.ι i) (y' : ℝ) (hy : 0 ≤ y') (u u' : ℂ) (l₁ l₂ : ℂ)
    (hl₁ : ‖l₁‖ ≤ 1) (hl₂ : ‖l₂‖ ≤ 1) (t : LineParameters h × LineParameters h) (p : B.P) :
    ‖b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') l₁ l₂ t p‖ ≤
      2 * ((PlaceDataMajorant W ψ p + PlaceDataMajorant W ψ (bar p)) * (nm p : ℝ) ^ (-(y' + W.ι i))) := by
  rw [b1_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj]
  have e1 := norm_Θ_le W i ψ hn y' u t.1 p hy hι
  have e2 := norm_Θ_le W i ψ hn y' u' t.2 (bar p) hy hι
  rw [ArtinGaloisProofs.A6Flat.norm_bar₃] at e2
  have hA : 0 ≤ PlaceDataMajorant W ψ p * (nm p : ℝ) ^ (-(y' + W.ι i)) :=
    mul_nonneg (majorant_nonneg₅ W ψ p) (by positivity)
  have hB : 0 ≤ PlaceDataMajorant W ψ (bar p) * (nm p : ℝ) ^ (-(y' + W.ι i)) :=
    mul_nonneg (majorant_nonneg₅ W ψ _) (by positivity)
  have f1 : ‖l₁‖ * ‖ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1 p‖ ≤ 2 * (PlaceDataMajorant W ψ p * (nm p : ℝ) ^ (-(y' + W.ι i))) :=
    (mul_le_of_le_one_left (norm_nonneg _) hl₁).trans e1
  have f2 : ‖l₂‖ * ‖ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2 (bar p)‖ ≤ 2 * (PlaceDataMajorant W ψ (bar p) * (nm p : ℝ) ^ (-(y' + W.ι i))) :=
    (mul_le_of_le_one_left (norm_nonneg _) hl₂).trans e2
  nlinarith

theorem b1_cont (hn : ∀ p : B.P, 2 ≤ nm p) (y' : ℝ) (u u' : ℂ) (l₁ l₂ : ℂ) (p : B.P) :
    Continuous fun t : LineParameters h × LineParameters h => b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') l₁ l₂ t p := by
  simp only [b1_apply]
  exact (continuous_const.mul ((cont_Θ W i ψ hn y' u p).comp continuous_fst)).add
    (continuous_const.mul (Complex.continuous_conj.comp ((cont_Θ W i ψ hn y' u' (bar p)).comp continuous_snd)))

end world
end ArtinGaloisProofs.A6Flat

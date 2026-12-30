import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.DataBoundsOnLines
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

theorem summable_Fb_majorant (hW : W.Ax c) (Y : Set (Option B.Form)) (hY : IsFormClass₂ B c.R Y) (hψ : ∀ a, ψ a ∈ Y)
    (hn : ∀ p : B.P, 2 ≤ nm p) (hι : 0 < W.ι i) (y' : ℝ) (hy : 0 ≤ y') (Θ₀ : B.P → ℂ)
    (hΘs : Summable fun p => ‖sh Θ₀ (y' + W.ι i / 2 : ℝ) p‖ ^ 2) :
    Summable fun p => 2 * ((PlaceDataMajorant W ψ p + PlaceDataMajorant W ψ (bar p)) * (nm p : ℝ) ^ (-(y' + W.ι i))) * ‖Θ₀ (bar p)‖ := by
  have hx : 0 < W.ι i / 2 := by linarith
  have hA := summable_Fb_mul_rpow_sq W c ψ hW Y hY hψ (W.ι i / 2) hx hn
  have hA' : Summable fun p => (PlaceDataMajorant W ψ (bar p) * (nm p : ℝ) ^ (-(W.ι i / 2))) ^ 2 := by
    have := summable_bar (B := B) hA
    refine this.congr fun p => ?_
    simp only [ArtinGaloisProofs.A6Flat.norm_bar₃]
  have hC : Summable fun p => (‖Θ₀ (bar p)‖ * (nm p : ℝ) ^ (-(y' + W.ι i / 2))) ^ 2 := by
    have := summable_bar (B := B) hΘs
    refine this.congr fun p => ?_
    simp only [sh, norm_mul, norm_nm_cpow_eq_rpow_re hn, neg_re, ofReal_re, ArtinGaloisProofs.A6Flat.norm_bar₃]
  have hp : ∀ p : B.P, (0 : ℝ) < nm p := fun p => by exact_mod_cast (by have := hn p; omega : 0 < nm p)
  have e : ∀ p : B.P, 2 * ((PlaceDataMajorant W ψ p + PlaceDataMajorant W ψ (bar p)) * (nm p : ℝ) ^ (-(y' + W.ι i))) * ‖Θ₀ (bar p)‖ =
      2 * ((PlaceDataMajorant W ψ p * (nm p : ℝ) ^ (-(W.ι i / 2))) * (‖Θ₀ (bar p)‖ * (nm p : ℝ) ^ (-(y' + W.ι i / 2))) +
        (PlaceDataMajorant W ψ (bar p) * (nm p : ℝ) ^ (-(W.ι i / 2))) * (‖Θ₀ (bar p)‖ * (nm p : ℝ) ^ (-(y' + W.ι i / 2)))) := by
    intro p
    have : (nm p : ℝ) ^ (-(y' + W.ι i)) = (nm p : ℝ) ^ (-(W.ι i / 2)) * (nm p : ℝ) ^ (-(y' + W.ι i / 2)) := by
      rw [← Real.rpow_add (hp p)]; congr 1; ring
    rw [this]; ring
  simp only [e]
  refine Summable.mul_left 2 (Summable.add ?_ ?_)
  · exact summable_mul_of_sq (fun p => mul_nonneg (majorant_nonneg₅ W ψ p) (by positivity))
      (fun p => mul_nonneg (norm_nonneg _) (by positivity)) hA hC
  · exact summable_mul_of_sq (fun p => mul_nonneg (majorant_nonneg₅ W ψ _) (by positivity))
      (fun p => mul_nonneg (norm_nonneg _) (by positivity)) hA' hC

theorem b1_decay (hn : ∀ p : B.P, 2 ≤ nm p) (hι : 0 ≤ W.ι i) (hϑ : 0 ≤ c.ϑ) (K : ℝ) (hK : 0 ≤ K)
    (hFb : ∀ p, PlaceDataMajorant W ψ p ≤ K * (nm p : ℝ) ^ (-c.ϑ)) (y' : ℝ) (hy : 0 ≤ y') (u u' : ℂ) (l₁ l₂ : ℂ)
    (hl₁ : ‖l₁‖ ≤ 1) (hl₂ : ‖l₂‖ ≤ 1) (t : LineParameters h × LineParameters h) (p : B.P) :
    ‖b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') l₁ l₂ t p‖ ≤
      (4 * K) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  refine (b1_le W i vdm ψ η j e₄ hn hι y' hy u u' l₁ l₂ hl₁ hl₂ t p).trans ?_
  have h1 := hFb p
  have h2 := hFb (bar p)
  rw [ArtinGaloisProofs.A6Flat.norm_bar₃] at h2
  have h3 := rpow_le_one' hn p (x := -(y' + W.ι i)) (by linarith)
  have h4 : (nm p : ℝ) ^ (-c.ϑ) ≤ (nm p : ℝ) ^ (-c.ϑ / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_trans one_le_two (hn p)) (by linarith)
  have h5 : 0 ≤ (nm p : ℝ) ^ (-(y' + W.ι i)) := by positivity
  have h6 := majorant_nonneg₅ W ψ p
  have h7 := majorant_nonneg₅ W ψ (bar p)
  have h8 : 0 ≤ (nm p : ℝ) ^ (-c.ϑ) := by positivity
  have : (PlaceDataMajorant W ψ p + PlaceDataMajorant W ψ (bar p)) * (nm p : ℝ) ^ (-(y' + W.ι i)) ≤ 2 * K * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    calc (PlaceDataMajorant W ψ p + PlaceDataMajorant W ψ (bar p)) * (nm p : ℝ) ^ (-(y' + W.ι i)) ≤ (PlaceDataMajorant W ψ p + PlaceDataMajorant W ψ (bar p)) * 1 :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
      _ ≤ 2 * K * (nm p : ℝ) ^ (-c.ϑ) := by linarith
      _ ≤ 2 * K * (nm p : ℝ) ^ (-c.ϑ / 2) := mul_le_mul_of_nonneg_left h4 (by linarith)
  linarith

end world
end ArtinGaloisProofs.A6Flat

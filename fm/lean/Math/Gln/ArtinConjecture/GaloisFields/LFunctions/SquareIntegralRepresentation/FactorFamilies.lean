import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.SquareSumMajorants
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

theorem lυ_zero (u : ℂ) (t : LineParameters h) : ArtinGalois.A9.lυ W i u t = ArtinGalois.CoefficientwiseIntegralClaims.lυ W i 0 u t := by
  simp [ArtinGalois.A9.lυ, ArtinGalois.CoefficientwiseIntegralClaims.lυ]
theorem lz_eq_lz_zero (t : LineParameters h) : ArtinGalois.A9.lz W i t = ArtinGalois.CoefficientwiseIntegralClaims.lz W i 0 t := by
  funext a; simp [ArtinGalois.A9.lz, ArtinGalois.CoefficientwiseIntegralClaims.lz]
theorem lα_zero (t : LineParameters h) : ArtinGalois.A9.lα W i t = ArtinGalois.CoefficientwiseIntegralClaims.lα W i 0 t := by
  simp [ArtinGalois.A9.lα, ArtinGalois.CoefficientwiseIntegralClaims.lα]

theorem QG_eq_QG_zero (u : ℂ) : ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ (ηlo W i) u = ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u := by
  funext t; unfold ArtinGalois.A9.KernelLineWeight ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight; rw [lυ_zero, lz_eq_lz_zero, lα_zero]

theorem Θφ_zero (u : ℂ) : ArtinGalois.A9.Θφ W i (h := h) u = ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i 0 u := by
  funext t; unfold ArtinGalois.A9.Θφ ArtinGalois.CoefficientwiseIntegralClaims.Θφ; rw [lυ_zero, lα_zero]

theorem Θψ_zero (u : ℂ) : ArtinGalois.A9.Θψ W i ψ u = ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ 0 u := by
  funext t; unfold ArtinGalois.A9.Θψ ArtinGalois.CoefficientwiseIntegralClaims.Θψ; rw [lυ_zero, lz_eq_lz_zero, lα_zero]

theorem Θ_bdd (hn : ∀ p : B.P, 2 ≤ nm p) (hι : 0 ≤ W.ι i) (hϑ : 0 ≤ c.ϑ) (K : ℝ) (hK : 0 ≤ K)
    (hFb : ∀ p, PlaceDataMajorant W ψ p ≤ K * (nm p : ℝ) ^ (-c.ϑ)) (y' : ℝ) (hy : 0 ≤ y') (u : ℂ) (t : LineParameters h) (p : B.P) :
    ‖ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t p‖ ≤ 2 * K := by
  refine (norm_Θ_le W i ψ hn y' u t p hy hι).trans ?_
  have h1 := rpow_le_one' hn p (x := -(y' + W.ι i)) (by linarith)
  have h2 := rpow_le_one' hn p (x := -c.ϑ) (by linarith)
  have h3 := majorant_nonneg₅ W ψ p
  have h4 : PlaceDataMajorant W ψ p ≤ K := (hFb p).trans (by nlinarith)
  have h5 : 0 ≤ (nm p : ℝ) ^ (-(y' + W.ι i)) := by positivity
  nlinarith

theorem fam_side (hn : ∀ p : B.P, 2 ≤ nm p) (hι : 0 ≤ W.ι i) (hϑ : 0 ≤ c.ϑ) (K : ℝ) (hK : 0 ≤ K)
    (hFb : ∀ p, PlaceDataMajorant W ψ p ≤ K * (nm p : ℝ) ^ (-c.ϑ)) (u : ℂ) (L : ℝ)
    (hI : Integrable (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u))
    (hF : ∀ κ : B.P →₀ ℕ, L < len κ → ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) κ = 0) :
    ArtinGalois.CoefficientwiseIntegralClaims.Fam volume (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u) (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u) L ∧
    ArtinGalois.CoefficientwiseIntegralClaims.Fam volume (fun t => conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t)) (fun t => st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t)) L := by
  refine ⟨⟨hI, fun p => (cont_Θ W i ψ hn 0 u p).measurable,
    ⟨2 * K, fun t p => Θ_bdd W c i ψ hn hι hϑ K hK hFb 0 le_rfl u t p⟩, hF⟩,
    ⟨int_conj hI, fun p => (Complex.continuous_conj.comp (cont_Θ W i ψ hn 0 u (bar p))).measurable,
    ⟨2 * K, fun t p => by
      show ‖conj (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t (bar p))‖ ≤ 2 * K
      rw [Complex.norm_conj]; exact Θ_bdd W c i ψ hn hι hϑ K hK hFb 0 le_rfl u t _⟩, fun μ hμ => ?_⟩⟩
  have e : (fun t => conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t) * mono (st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t)) μ) =
      fun t => conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) (monomialCompBar μ)) := by
    funext t; rw [mono_st, map_mul]
  rw [e, integral_conj, hF _ (by rw [len_mbar_eq]; exact hμ), map_zero]

end world
end ArtinGaloisProofs.A6Flat

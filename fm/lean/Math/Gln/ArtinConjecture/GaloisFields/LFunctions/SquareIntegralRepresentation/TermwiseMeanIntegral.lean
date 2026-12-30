import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.RightSideTerms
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
  (η : Fin h → ℝ → ℂ) (j : ℤ) (e₂ e₄ : ℝ)

theorem termwise_mean_integral (hMI : ArtinGalois.CoefficientwiseIntegralClaims.MeanInt) (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hPax : B.toPlaces.HasBoundedNormMultiplicity) (hA3 : W.A3 c)
    (o : W.Ω i) (hmean : ∀ (F : W.Pt i → ℂ) a, W.mean i F a = W.placewiseMean i (fun g => F (o, g)) a)
    (hW : W.Ax c) (Y : Set (Option B.Form)) (hY : IsFormClass₂ B c.R Y) (hψ : ∀ a, ψ a ∈ Y)
    (hn : ∀ p : B.P, 2 ≤ nm p) (hnm : ∀ p : B.P, 1 ≤ nm p) (hι : 0 < W.ι i) (hϑ : 0 ≤ c.ϑ) (K : ℝ) (hK : 0 ≤ K)
    (hFb : ∀ p, PlaceDataMajorant W ψ p ≤ K * (nm p : ℝ) ^ (-c.ϑ)) (y' : ℝ) (hy : 0 ≤ y') (u u' : ℂ)
    (bigp : B.P → Prop) (TT : Finset (B.P →₀ ℕ)) (L : ℝ) (hL : 1 ≤ L)
    (hX : (side W i vdm ψ η j e₄ y' u).HasFactorAnalyticInputs volume bigp TT L) (hX' : (side W i vdm ψ η j e₄ y' u').HasFactorAnalyticInputs volume bigp TT L)
    (S₂ : Finset (B.P →₀ ℕ)) (hS₂ : ∀ μ, μ ∈ S₂ ↔ (len μ : ℝ) ≤ L * L)
    (κ : SeparatedTermData B.toPlaces) (hl₁ : ‖κ.l₁‖ ≤ 1) (hl₂ : ‖κ.l₂‖ ≤ 1) (ν₁ ν₂ : B.P →₀ ℕ)
    (h₁ : ∀ p ∈ ν₁.support, bigp p) (h₂ : ∀ p ∈ ν₂.support, bigp p)
    (Θ₀ : B.P → ℂ) (M : ℝ) (hΘ : ∀ p, ‖Θ₀ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2))
    (hΘs : Summable fun p => ‖sh Θ₀ (y' + W.ι i / 2 : ℝ) p‖ ^ 2)
    (f : W.Pt i → ℂ) (l' : ℝ) (hl' : 1 ≤ l') (hFt : (fun g => Ftf W c i e₂ f ν₁ ν₂ (o, g)) ∈ W.LenK i l') :
    Integrable (TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ κ ν₁ ν₂) (volume.prod volume) ∧
    W.placewiseMean i (fun g => Ftf W c i e₂ f ν₁ ν₂ (o, g) *
        ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (QuadraticExpSeries fun p (z : W.Pt i) => W.x i p z.2) (volume.prod volume)
          (ProductMonomialIntegrand (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') κ.Fs κ.d κ.s₁ κ.s₂ ν₁ ν₂)
          (b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') κ.l₁ κ.l₂) (o, g)) Θ₀ =
      ∫ t, TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ κ ν₁ ν₂ t ∂(volume.prod volume) := by
  obtain ⟨hF, hz⟩ := fam_tgt W c i vdm ψ η j e₄ hMexp hnm hn hι.le hϑ K hK hFb y' hy u u' bigp TT L hL hX hX' S₂ hS₂
    κ.Fs κ.d κ.s₁ κ.s₂ κ.l₁ κ.l₂ hl₁ hl₂ ν₁ ν₂ h₁ h₂
  have hM : ∀ p, ‖Θ₀ p‖ ≤ max (4 * K) M * (nm p : ℝ) ^ (-c.ϑ / 2) := fun p =>
    (hΘ p).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact mean_intS_eq_integral_mul_mean W c i hMI hMexp hPax hA3 o hmean (volume.prod volume) _ _ Θ₀
    (fun p => 2 * ((PlaceDataMajorant W ψ p + PlaceDataMajorant W ψ (bar p)) * (nm p : ℝ) ^ (-(y' + W.ι i))) * ‖Θ₀ (bar p)‖)
    (L * L) (max (4 * K) M) l' hl' hF S₂ hz
    (fun t p hp => b1_off W i vdm ψ η j e₄ y' u u' κ.l₁ κ.l₂ t p hp)
    (fun t p => (b1_decay W c i vdm ψ η j e₄ hn hι.le hϑ K hK hFb y' hy u u' κ.l₁ κ.l₂ hl₁ hl₂ t p).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) hM
    (summable_Fb_majorant W c i ψ hW Y hY hψ hn hι y' hy Θ₀ hΘs)
    (fun t p => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (b1_le W i vdm ψ η j e₄ hn hι.le y' hy u u' κ.l₁ κ.l₂ hl₁ hl₂ t p)
        (norm_nonneg _))
    _ hFt

end world
end ArtinGaloisProofs.A6Flat

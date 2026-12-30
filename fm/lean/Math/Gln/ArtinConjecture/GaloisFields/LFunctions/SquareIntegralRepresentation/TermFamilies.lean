import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.MeanMajorant
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false

section two
variable {P : Places} {U U' ι : Type} [MeasurableSpace U] [MeasurableSpace U']
variable (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (m : Measure U) (m' : Measure U') [SigmaFinite m] [SigmaFinite m']
  (X : Side P U) (X' : Side P U') (bigp : P.P → Prop) (TT : Finset (P.P →₀ ℕ)) (L : ℝ)
  (hX : X.HasFactorAnalyticInputs m bigp TT L) (hX' : X'.HasFactorAnalyticInputs m' bigp TT L) (Fs : Finset ι) (d : ι → ℂ) (s₁ s₂ : ι → Shape P) (l₁ l₂ : ℂ)

include hMexp hX hX' in
theorem tgt_zero_all (ν₁ ν₂ : P.P →₀ ℕ) (h₁ : ∀ p ∈ ν₁.support, bigp p) (h₂ : ∀ p ∈ ν₂.support, bigp p)
    (hnot : ν₁ ∉ TT ∨ ν₂ ∉ TT) (κ : P.P →₀ ℕ) :
    monomialMoment (m.prod m') (ProductMonomialIntegrand X X' Fs d s₁ s₂ ν₁ ν₂) (b1 X X' l₁ l₂) κ = 0 := by
  rw [(target_eq_sum_integral_mul_conj_integral hMexp m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ ν₁ ν₂ κ).2]
  refine Finset.sum_eq_zero fun q _ => ?_
  rcases hnot with h | h
  · rw [hX.kzero _ _ h₁ h, zero_mul, mul_zero]
  · rw [hX'.kzero _ _ h₂ h, map_zero, mul_zero, mul_zero]

include hMexp hX hX' in
theorem tgt_int (ν₁ ν₂ : P.P →₀ ℕ) : Integrable (ProductMonomialIntegrand X X' Fs d s₁ s₂ ν₁ ν₂) (m.prod m') := by
  refine (target_eq_sum_integral_mul_conj_integral hMexp m m' X X' bigp TT L hX hX' Fs d s₁ s₂ 1 1 ν₁ ν₂ 0).1.congr
    (Filter.Eventually.of_forall fun t => ?_)
  simp only [mono_zero, mul_one]

end two

section world
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form)
  (η : Fin h → ℝ → ℂ) (j : ℤ) (e₄ : ℝ)

theorem fam_tgt (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hnm : ∀ p : B.P, 1 ≤ nm p) (hn : ∀ p : B.P, 2 ≤ nm p) (hι : 0 ≤ W.ι i)
    (hϑ : 0 ≤ c.ϑ) (K : ℝ) (hK : 0 ≤ K) (hFb : ∀ p, PlaceDataMajorant W ψ p ≤ K * (nm p : ℝ) ^ (-c.ϑ)) (y' : ℝ) (hy : 0 ≤ y')
    (u u' : ℂ) (bigp : B.P → Prop) (TT : Finset (B.P →₀ ℕ)) (L : ℝ) (hL : 1 ≤ L)
    (hX : (side W i vdm ψ η j e₄ y' u).HasFactorAnalyticInputs volume bigp TT L) (hX' : (side W i vdm ψ η j e₄ y' u').HasFactorAnalyticInputs volume bigp TT L)
    (S₂ : Finset (B.P →₀ ℕ)) (hS₂ : ∀ μ, μ ∈ S₂ ↔ (len μ : ℝ) ≤ L * L)
    {ι : Type} (Fs : Finset ι) (d : ι → ℂ) (s₁ s₂ : ι → Shape B.toPlaces) (l₁ l₂ : ℂ)
    (hl₁ : ‖l₁‖ ≤ 1) (hl₂ : ‖l₂‖ ≤ 1) (ν₁ ν₂ : B.P →₀ ℕ) (h₁ : ∀ p ∈ ν₁.support, bigp p)
    (h₂ : ∀ p ∈ ν₂.support, bigp p) :
    ArtinGalois.CoefficientwiseIntegralClaims.Fam (volume.prod volume)
      (ProductMonomialIntegrand (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') Fs d s₁ s₂ ν₁ ν₂)
      (b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') l₁ l₂) (L * L) ∧
    ∀ κ ∉ S₂, monomialMoment (volume.prod volume)
      (ProductMonomialIntegrand (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') Fs d s₁ s₂ ν₁ ν₂)
      (b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') l₁ l₂) κ = 0 := by
  have hz : ∀ κ ∉ S₂, monomialMoment (volume.prod volume)
      (ProductMonomialIntegrand (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') Fs d s₁ s₂ ν₁ ν₂)
      (b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') l₁ l₂) κ = 0 := by
    intro κ hκ
    by_cases hb : ν₁ ∈ TT ∧ ν₂ ∈ TT
    · exact tgt_zero hMexp hnm volume volume _ _ bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ hL S₂ hS₂ ν₁ ν₂ hb.1 hb.2 κ hκ
    · exact tgt_zero_all hMexp volume volume _ _ bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ ν₁ ν₂ h₁ h₂
        (by by_contra hc; push Not at hc; exact hb hc) κ
  refine ⟨⟨tgt_int hMexp volume volume _ _ bigp TT L hX hX' Fs d s₁ s₂ ν₁ ν₂,
    fun p => (b1_cont W i vdm ψ η j e₄ hn y' u u' l₁ l₂ p).measurable,
    ⟨4 * K, fun t p => (b1_decay W c i vdm ψ η j e₄ hn hι hϑ K hK hFb y' hy u u' l₁ l₂ hl₁ hl₂ t p).trans ?_⟩,
    fun κ hκ => hz κ ?_⟩, hz⟩
  · have := rpow_le_one' hn p (x := -c.ϑ / 2) (by linarith)
    nlinarith
  · rw [hS₂]; linarith

end world
end ArtinGaloisProofs.A6Flat

import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.TermwiseMeanIntegral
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

theorem term_left (y' : ℝ) (u u' : ℂ) (f : W.Pt i → ℂ) (Θ₀ : B.P → ℂ) (l₂ sg : ℂ) (ν₁ ν₂ : B.P →₀ ℕ)
    (h0 : ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν₁ = 0) :
    ∫ t, TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ ⟨F1 B.toPlaces, d1, s0, s0, 0, l₂, sg⟩ ν₁ ν₂ t
      ∂(volume.prod volume) = 0 := by
  have e : TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ ⟨F1 B.toPlaces, d1, s0, s0, 0, l₂, sg⟩ ν₁ ν₂ =
      fun t => (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t.1 * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t.1) ν₁) *
        (conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u' t.2 * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u' t.2) ν₂) *
          D (fun p => l₂ * st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2) p) Θ₀ *
          W.mean i (Ftf W c i e₂ f ν₁ ν₂) (Θ₀ + fun p => l₂ * st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2) p)) := by
    funext t
    have hb : b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') 0 l₂ t =
        fun p => l₂ * st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2) p := by
      funext p; simp [b1, side]
    have hs : separatedWeightShiftedLines (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') (F1 B.toPlaces) d1 s0 s0 t = 1 := by
      unfold separatedWeightShiftedLines; exact separatedWeight_one _ _ _ _ _ _
    simp only [TermOnShiftedLines, ProductMonomialIntegrand, hb, hs]
    simp only [side]
    ring
  rw [e, integral_prod_mul (fun t => ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν₁)
    (fun t => conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u' t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u' t) ν₂) *
      D (fun p => l₂ * st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t) p) Θ₀ *
      W.mean i (Ftf W c i e₂ f ν₁ ν₂) (Θ₀ + fun p => l₂ * st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t) p)), h0, zero_mul]

theorem term_right (y' : ℝ) (u u' : ℂ) (f : W.Pt i → ℂ) (Θ₀ : B.P → ℂ) (l₁ sg : ℂ) (ν₁ ν₂ : B.P →₀ ℕ)
    (h0 : ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u' t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u' t) ν₂ = 0) :
    ∫ t, TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ ⟨F1 B.toPlaces, d1, s0, s0, l₁, 0, sg⟩ ν₁ ν₂ t
      ∂(volume.prod volume) = 0 := by
  have e : TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ ⟨F1 B.toPlaces, d1, s0, s0, l₁, 0, sg⟩ ν₁ ν₂ =
      fun t => (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t.1 * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t.1) ν₁ *
          D (fun p => l₁ * ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1 p) Θ₀ *
          W.mean i (Ftf W c i e₂ f ν₁ ν₂) (Θ₀ + fun p => l₁ * ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1 p)) *
        conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u' t.2 * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u' t.2) ν₂) := by
    funext t
    have hb : b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') l₁ 0 t =
        fun p => l₁ * ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1 p := by
      funext p; simp [b1, side]
    have hs : separatedWeightShiftedLines (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') (F1 B.toPlaces) d1 s0 s0 t = 1 := by
      unfold separatedWeightShiftedLines; exact separatedWeight_one _ _ _ _ _ _
    simp only [TermOnShiftedLines, ProductMonomialIntegrand, hb, hs]
    simp only [side]
    ring
  rw [e, integral_prod_mul (fun t => ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν₁ *
      D (fun p => l₁ * ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t p) Θ₀ *
      W.mean i (Ftf W c i e₂ f ν₁ ν₂) (Θ₀ + fun p => l₁ * ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t p))
    (fun t => conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u' t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u' t) ν₂)),
    integral_conj, h0, map_zero, mul_zero]

theorem low_term (SY : Finset (B.P →₀ ℕ)) (Y : ℝ) (y' : ℝ) (u u' : ℂ) (f : W.Pt i → ℂ) (Θ₀ : B.P → ℂ)
    (ν₁ ν₂ : B.P →₀ ℕ)
    (h₁ : ν₁ ≠ 0 → ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν₁ = 0)
    (h₂ : ν₂ ≠ 0 → ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u' t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u' t) ν₂ = 0) (q : Fin 4) :
    (termKindData SY Y q).l₁ ^ dg ν₁ * (termKindData SY Y q).l₂ ^ dg ν₂ *
      ∫ t, TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ (termKindData SY Y q) ν₁ ν₂ t ∂(volume.prod volume) =
    ∫ t, TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ (termKindData SY Y q) ν₁ ν₂ t ∂(volume.prod volume) := by
  have z1 : ν₁ = 0 ∨ ν₁ ≠ 0 := em _
  have z2 : ν₂ = 0 ∨ ν₂ ≠ 0 := em _
  have hd : ∀ ν : B.P →₀ ℕ, ν = 0 → dg ν = 0 := fun ν h' => by subst h'; simp [dg]
  fin_cases q
  · simp [termKindData]
  · rcases z2 with e | e
    · simp [termKindData, hd _ e]
    · have := term_right W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ 1 (-1) ν₁ ν₂ (h₂ e)
      simp only [termKindData] at this ⊢
      rw [this, mul_zero]
  · rcases z1 with e | e
    · simp [termKindData, hd _ e]
    · have := term_left W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ 1 (-1) ν₁ ν₂ (h₁ e)
      simp only [termKindData] at this ⊢
      rw [this, mul_zero]
  · rcases z1 with e | e
    · rcases z2 with e' | e'
      · simp [termKindData, hd _ e, hd _ e']
      · have := term_right W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ 0 1 ν₁ ν₂ (h₂ e')
        simp only [termKindData] at this ⊢
        rw [this, mul_zero]
    · have := term_left W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ 0 1 ν₁ ν₂ (h₁ e)
      simp only [termKindData] at this ⊢
      rw [this, mul_zero]

end world
end ArtinGaloisProofs.A6Flat

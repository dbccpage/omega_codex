import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.InterpolationForm
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.FromExistence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace FamilyOfInterpolation

theorem spanningFamily_exists_of_interpolation (hR : SpanOfInterpolation.RpE) : SpanningFamilyExistsBound.FmE := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S U hS hG n hn
  obtain ⟨V, r, d, G, φ, α, hdet, hα, hEq, hG', hrep⟩ := hR p K k Ω hp hU h T hT C₁ C₂ S U hS hG n hn
  refine ⟨r * d, fun k x => G (finProdFinEquiv.symm k).1 x (α (finProdFinEquiv.symm k).2),
    fun k => hEq _ _, fun L Ψ hΨ => ?_⟩
  obtain ⟨v, c, hc, hv, hx⟩ := hrep L Ψ hΨ
  exact SpanOfInterpolation.span_of_interp (k0 K k Ω) G φ α hdet hα hG' L (MinimalSubspaceStatements.k0_le hU L hΨ.1) Ψ v c hc hv hx

theorem spanningFamily_bound_of_interpolation (hR : SpanOfInterpolation.RpB) : SpanningFamilyExistsBound.FmB := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hM1 hM2 U hG
  obtain ⟨c, hc⟩ := hR p K k Ω hp hU h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hM1 hM2 U hG
  refine ⟨c, fun S e1 e2 e3 e4 hS hm a D ha hK => ?_⟩
  obtain ⟨V, r, d, G, φ, α, hr, hd, hdet, hα, hEq, hG', hrep⟩ := hc S e1 e2 e3 e4 hS hm a D ha hK
  refine ⟨r * d, fun k x => G (finProdFinEquiv.symm k).1 x (α (finProdFinEquiv.symm k).2),
    Nat.mul_le_mul hr hd, fun k => hEq _ _, fun L Ψ hΨ => ?_⟩
  obtain ⟨v, c', hc', hv, hx⟩ := hrep L Ψ hΨ
  exact SpanOfInterpolation.span_of_interp (k0 K k Ω) G φ α hdet hα hG' L (MinimalSubspaceStatements.k0_le hU L hΨ.1) Ψ v c' hc' hv hx

theorem minimalSubspace_of_interpolation (hL2 : L2) (hR : SpanOfInterpolation.RpE) : N0a :=
  minimalSubspace_of_existence hL2 (SpanningFamilyExistsBound.existence_of_spanningFamily (spanningFamily_exists_of_interpolation hR))

theorem tensorSubspaceSecondProperty_of_interpolation (hR : SpanOfInterpolation.RpB) : TensorSubspaceSecondProperty :=
  BoundedSpace₂.sa_of_bd (SpanningFamilyExistsBound.bounded_of_spanningFamily (spanningFamily_bound_of_interpolation hR))

end FamilyOfInterpolation

end PadicSections.G.Mv

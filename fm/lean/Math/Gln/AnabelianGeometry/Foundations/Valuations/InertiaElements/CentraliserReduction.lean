import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.CentraliserStatements
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.TameInertiaReduction

noncomputable section

namespace PadicSections
namespace G

def InertiaNormalizerCommutes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K']
    [Algebra F K'], B.IsFunField F K' → ∀ (r : ℕ) (s : ValuationSubring (HE.Cl K'))
    (ta y : HE.GK K'), r.Prime → r ≠ p → HE.IsProLElement r ta → HE.InertAt ta s → HE.InertAt y s →
    y * ta * y⁻¹ ∈ closure (Subgroup.zpowers ta : Set (HE.GK K')) → Commute y ta

section
variable {C : Type} [Field C]

private theorem inertAt_mul₄ {g h : HE.GK C} {u : ValuationSubring (HE.Cl C)}
    (hg : HE.InertAt g u) (hh : HE.InertAt h u) : HE.InertAt (g * h) u := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · show g (h a) ∈ u ↔ a ∈ u
    rw [hg.1, hh.1]
  · have e : (g * h) a - a = (g (h a) - h a) + (h a - a) := by
      show g (h a) - a = _
      ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (hg.2 _ ((hh.1 a).2 ha)) (hh.2 _ ha))

private theorem inertAt_inv₃ {g : HE.GK C} {u : ValuationSubring (HE.Cl C)}
    (hg : HE.InertAt g u) : HE.InertAt g⁻¹ u := by
  have hs : ∀ a, g⁻¹ a ∈ u ↔ a ∈ u := by
    intro a
    rw [← hg.1 (g⁻¹ a)]
    show g (g.symm a) ∈ u ↔ a ∈ u
    rw [g.apply_symm_apply]
  refine ⟨hs, fun a ha => ?_⟩
  have hb := hg.2 (g⁻¹ a) ((hs a).2 ha)
  have e : g⁻¹ a - a = -(g (g⁻¹ a) - g⁻¹ a) := by
    have : g (g⁻¹ a) = a := g.apply_symm_apply a
    rw [this]; ring
  rw [e, Valuation.map_neg]
  exact hb

end

theorem inertia_centralizing_conjugate_of_tame (hT : TameInertiaProperty) (hC : InertiaNormalizerCommutes) : InertiaCentralizingConjugate := by
  intro p _ F K' _ _ _ _ _ hK r r' s ta si hr hr' hrp hr'p hP hI hS hsi hsiP
  obtain ⟨h, hh, hmem⟩ := hT p F K' hK r r' s ta si hr hr' hrp hr'p hP hI hS hsiP hsi
  have hy : HE.InertAt (h⁻¹ * si * h) s :=
    inertAt_mul₄ (inertAt_mul₄ (inertAt_inv₃ hh) hsi) hh
  refine ⟨h⁻¹, inertAt_inv₃ hh, ?_⟩
  rw [inv_inv]
  exact hC p F K' hK r s ta _ hr hrp hP hI hy hmem

end G
end PadicSections

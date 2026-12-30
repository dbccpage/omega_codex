import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ValuationInvariant
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.FrobeniusExistenceStatement

noncomputable section

namespace PadicSections
namespace G

theorem galois_inv_apply_apply {C : Type} [Field C] (g : HE.GK C) (a : HE.Cl C) :
    g⁻¹ (g a) = a := by
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem wildInertia_inv_mul {C : Type} [Field C] (w : ValuationSubring (HE.Cl C)) (g g' : HE.GK C)
    (hg : IsWildInertia g w) (hg' : IsWildInertia g' w) : IsWildInertia (g⁻¹ * g') w := by
  have hi := inv_apply_mem_valuationSubring_iff hg.1.1
  have hvi : ∀ y, w.valuation (g⁻¹ y) = w.valuation y := fun y => valuation_galois_apply_eq_of_stabilizes hi y
  refine ⟨⟨fun a => ?_, fun a ha => ?_⟩, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, hi, hg'.1.1]
  · rw [AlgEquiv.mul_apply]
    have e : g⁻¹ (g' a) - a = g⁻¹ ((g' a - a) - (g a - a)) := by
      rw [map_sub, map_sub, map_sub, galois_inv_apply_apply]; ring
    rw [e, hvi]
    exact Valuation.map_sub_lt _ (hg'.1.2 a ha) (hg.1.2 a ha)
  · have hga : g a ≠ 0 := by
      intro h; apply ha; rw [← galois_inv_apply_apply g a, h, map_zero]
    have e : g⁻¹ (g' a) * a⁻¹ - 1 = g⁻¹ (g' a * (g a)⁻¹ - 1) := by
      rw [map_sub, map_mul, map_inv₀, galois_inv_apply_apply, map_one]
    rw [AlgEquiv.mul_apply, e, hvi]
    set u := g' a * a⁻¹
    set t := g a * a⁻¹
    have hu := hg'.2 a ha
    have ht := hg.2 a ha
    have ht1 : w.valuation t = 1 := by
      have := Valuation.map_eq_of_sub_lt w.valuation (x := 1) (y := t) (by rw [map_one]; exact ht)
      rwa [map_one] at this
    have ht0 : t ≠ 0 := by
      intro h; rw [h, map_zero] at ht1; exact zero_ne_one ht1
    have e2 : g' a * (g a)⁻¹ - 1 = ((u - 1) - (t - 1)) * t⁻¹ := by
      have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
      simp only [u, t]
      field_simp
      ring
    rw [e2, map_mul, map_inv₀, ht1, inv_one, mul_one]
    exact Valuation.map_sub_lt _ hu ht

end G
end PadicSections

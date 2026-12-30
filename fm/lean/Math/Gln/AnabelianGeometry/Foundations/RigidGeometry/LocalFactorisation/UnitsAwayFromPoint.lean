import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.Lemmas
import Gln.AnabelianGeometry.Foundations.RigidGeometry.BoundedSeries.ProductBound
noncomputable section
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section SectionFourierCoefficients
variable {B L : Type} [NormedField B] [Field L] [Algebra B L]

theorem valuation_ne_zero_of_isUnif₅ (V : HPlace B L) {t : L} (ht : IsUnif V t) : V.1.valuation t ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a : L, a ∉ V.1 := by
    by_contra hc
    push Not at hc
    exact V.2.2 (eq_top_iff.2 fun x _ => hc x)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ V.1.zero_mem)
  have hi : a⁻¹ ∈ V.1 := (V.1.mem_or_inv_mem a).resolve_left ha
  have h1 : V.1.valuation a⁻¹ ≤ 1 := (V.1.valuation_le_one_iff _).2 hi
  have h2 : V.1.valuation a⁻¹ ≠ 1 := fun h => ha ((V.1.valuation_le_one_iff _).1 (by
    rw [map_inv₀, inv_eq_one] at h; rw [h]))
  have h3 : V.1.valuation a⁻¹ ≤ V.1.valuation t := ht.2 _ (lt_of_le_of_ne h1 h2)
  intro h0
  rw [h0] at h3
  exact (inv_ne_zero ha0) ((Valuation.zero_iff _).1 (le_antisymm h3 zero_le))

theorem valuation_sub_eq_one_of_ne₃ (V : HPlace B L) {t : L} {z0 z : B} (ht : IsUnif V (t - algebraMap B L z0)) (hz : z ≠ z0) :
    V.1.valuation (t - algebraMap B L z) = 1 := by
  have e : t - algebraMap B L z = algebraMap B L (z0 - z) + (t - algebraMap B L z0) := by
    rw [map_sub]; ring
  have hc := place_valuation_algebraMap_eq_one₂ V (sub_ne_zero.2 (Ne.symm hz))
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact ht.1), hc]
end SectionFourierCoefficients
end PadicSections.G.LocalCurveModels

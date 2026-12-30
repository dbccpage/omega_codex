import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.ValueAtPlace

noncomputable section

namespace PadicSections
namespace G
namespace KloostermanFixedPlaceAux

open PadicSections.B PadicSections.O Polynomial

section
variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

theorem mem_push_place_iff_of_eigen (T : ConstantPreservingAut₃ K Y) (V : HPlace K Y) {w : Y} {u : K} (hu : u ≠ 0)
    (hT : T.σ w = algebraMap K Y u * w) : w ∈ (HPlace.push T V).1 ↔ w ∈ V.1 := by
  rw [← (HPlace.push T V).1.valuation_le_one_iff, ← V.1.valuation_le_one_iff,
    ← PlaceResidueConstants.push_le T V w, hT, PlaceResidueConstants.place_valuation_algebraMap_mul _ hu]

theorem inv_mem (V : HPlace K Y) {z : Y} {a : K} (ha : a ≠ 0)
    (h : V.1.valuation (z - algebraMap K Y a) < 1) : z⁻¹ ∈ V.1 := by
  have h1 : V.1.valuation (algebraMap K Y a) = 1 := PadicSections.V.CPDeg1_vconst V ha
  have e : z = algebraMap K Y a + (z - algebraMap K Y a) := by ring
  have h2 : V.1.valuation z = 1 := by
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact h), h1]
  rw [← V.1.valuation_le_one_iff, map_inv₀, h2, inv_one]

theorem not_both (V : HPlace K Y) {z : Y} {c : K} (hz : z ∉ V.1)
    (hc : algebraMap K Y c / z ∉ V.1) : False := by
  rcases V.1.mem_or_inv_mem z with h | h
  · exact hz h
  · exact hc (by rw [div_eq_mul_inv]; exact V.1.mul_mem _ _ (V.2.1 c) h)

theorem trans (hF : IsFunField K Y) {z y : Y} (N : ℕ) (c : K)
    (heq : y ^ 2 + y = z ^ N + (algebraMap K Y c / z) ^ N)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) : Transcendental K z := by
  intro halg
  obtain ⟨e, he⟩ := hF.2.2 z halg
  have hy : IsAlgebraic K y := by
    refine ⟨X ^ 2 + X - C (e ^ N + (c / e) ^ N), ?_, ?_⟩
    · intro h0
      have := congrArg (fun g => g.coeff 2) h0
      rw [coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_C] at this
      simp at this
    · simp only [map_sub, map_add, map_pow, aeval_X, aeval_C, map_div₀]
      rw [heq, he, sub_self]
  obtain ⟨d, hd⟩ := hF.2.2 y hy
  obtain ⟨x, hxt, -⟩ := hF.2.1
  have hle : IntermediateField.adjoin K ({z, y} : Set Y) ≤ ⊥ := by
    rw [IntermediateField.adjoin_le_iff]
    intro w hw
    obtain hw | hw := hw
    · rw [hw]; exact IntermediateField.mem_bot.2 ⟨e, he⟩
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]; exact IntermediateField.mem_bot.2 ⟨d, hd⟩
  obtain ⟨e', he'⟩ := IntermediateField.mem_bot.1 (hle (hgen x))
  exact hxt (he' ▸ isAlgebraic_algebraMap e')

end

end KloostermanFixedPlaceAux
end G
end PadicSections

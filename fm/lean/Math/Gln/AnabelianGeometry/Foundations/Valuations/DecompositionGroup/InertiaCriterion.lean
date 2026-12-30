import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.FiniteResidueField

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

variable {K : Type} [Field K] {p : ℕ}

theorem valuation_map_lt_one_of_stabilises (u : ValuationSubring (HE.Cl K)) {h : HE.GK K} (hk : ∀ a, h a ∈ u ↔ a ∈ u)
    {y : HE.Cl K} (hy : u.valuation y < 1) : u.valuation (h y) < 1 := by
  by_cases hy0 : y = 0
  · rw [hy0, map_zero, map_zero]; exact zero_lt_one
  have hyu : y ∈ u := (u.valuation_le_one_iff y).1 hy.le
  have hhy : h y ∈ u := (hk y).2 hyu
  rcases lt_or_eq_of_le ((u.valuation_le_one_iff _).2 hhy) with hlt | heq
  · exact hlt
  · exfalso
    have hinv : (h y)⁻¹ ∈ u := by
      rw [← u.valuation_le_one_iff, map_inv₀, heq, inv_one]
    have : y⁻¹ ∈ u := by
      rw [← hk, map_inv₀]; exact hinv
    rw [← u.valuation_le_one_iff, map_inv₀] at this
    have h0 : u.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
    have h2 : 1 ≤ u.valuation y := (inv_le_one₀ (zero_lt_iff.2 h0)).1 this
    exact absurd hy (not_lt.2 h2)

theorem inertAt_of_fixes_constants [Fact p.Prime] [CharP (HE.Cl K) p] (u : ValuationSubring (HE.Cl K)) {d : ℕ}
    (hd : HE.DegIs p u d) {h : HE.GK K} (hk : ∀ a, h a ∈ u ↔ a ∈ u)
    (hc : ∀ c ∈ HE.kSet (K := K) p, h c = c) : HE.InertAt h u := by
  refine ⟨hk, fun a ha => ?_⟩
  obtain ⟨c, hcs, hv⟩ := exists_const_congr_of_finite_residueField u hd ha
  have h1 := valuation_map_lt_one_of_stabilises u hk hv
  have heq : h a - a = h (a - c) - (a - c) := by
    rw [map_sub, hc c hcs]; ring
  rw [heq]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hv)

end FamCut
end G
end PadicSections

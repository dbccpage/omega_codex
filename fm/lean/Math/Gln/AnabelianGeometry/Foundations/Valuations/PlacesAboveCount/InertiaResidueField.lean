import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.CountLemmas
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G

def ResidueIsConstant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
    W.comap (HE.kz (F := ZMod p) p).val.toRingHom ≠ ⊤ →
    ∀ a ∈ W, ∃ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, W.valuation (a - c) < 1

theorem valuation_lt_one_iff_inv_notMem₆ {L : Type} [Field L] (W : ValuationSubring L) (x : L) (hx : x ≠ 0) :
    W.valuation x < 1 ↔ x⁻¹ ∉ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < W.valuation x := by
    rw [zero_lt_iff]; simpa using hx
  exact (one_lt_inv₀ h0).symm

theorem geometricDecompositionIsInertia_of_residueIsConstant (hR : ResidueIsConstant) : GeometricDecompositionIsInertia := by
  intro p _ W hw g hgk hgW
  have hmem : ∀ x, g x ∈ W ↔ x ∈ W := by
    intro x
    have := congrArg (fun V => g x ∈ V) hgW
    simp only [HE.act, ValuationSubring.mem_comap] at this
    rw [← this]
    exact iff_of_eq (congrArg (· ∈ W) (g.symm_apply_apply x))
  have hsmall : ∀ x, W.valuation x < 1 → W.valuation (g x) < 1 := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0, map_zero, map_zero]; exact zero_lt_one
    have hg0 : g x ≠ 0 := by simpa using h0
    rw [valuation_lt_one_iff_inv_notMem₆ W x h0] at hx
    rw [valuation_lt_one_iff_inv_notMem₆ W _ hg0, ← map_inv₀, hmem]
    exact hx
  refine ⟨hmem, fun a ha => ?_⟩
  obtain ⟨c, hc, hac⟩ := hR p W hw a ha
  have hgc : g c = c := hgk c (IntermediateField.subset_adjoin _ _ hc)
  have e : g a - a = g (a - c) - (a - c) := by rw [map_sub, hgc]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hsmall _ hac) hac)

end G
end PadicSections

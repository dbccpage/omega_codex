import Gln.AnabelianGeometry.Foundations.ModuliSpaces.AdditionalMarkings.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.PicardMap
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Genus

namespace PadicSections
namespace G
namespace AdditionalMarkingTuples
open B HR LabelledCurveModuli
noncomputable section

theorem valuation_lt_one_iff_mem_and_inv_notMem₁₂ {F : Type} [Field F] (V : ValuationSubring F) (x : F) :
    V.valuation x < 1 ↔ x ∈ V ∧ (x ≠ 0 → x⁻¹ ∉ V) := by
  constructor
  · intro h
    refine ⟨(V.valuation_le_one_iff x).1 h.le, fun hx hinv => ?_⟩
    have h1 := (V.valuation_le_one_iff _).2 hinv
    have h2 : V.valuation (x * x⁻¹) = 1 := by rw [mul_inv_cancel₀ hx, map_one]
    rw [map_mul] at h2
    have : V.valuation x * V.valuation x⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h1) h
    exact absurd h2 this.ne
  · rintro ⟨hx, hinv⟩
    by_cases h0 : x = 0
    · simp [h0]
    rcases lt_or_eq_of_le ((V.valuation_le_one_iff x).2 hx) with h | h
    · exact h
    · exfalso
      apply hinv h0
      rw [← V.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem valuation_comap_lt_one_iff₁₂ {K F : Type} [Field K] [Field F] (ι : K →+* F) (V : ValuationSubring F) (x : K) :
    (V.comap ι).valuation x < 1 ↔ V.valuation (ι x) < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_notMem₁₂, valuation_lt_one_iff_mem_and_inv_notMem₁₂, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀]
  simp only [ne_eq, map_eq_zero]

theorem valAt_iff_valAt_map {k k' L L' : Type} [Field k] [Field k'] [Field L] [Field L'] [Algebra k L] [Algebra k' L']
    (s : k →+* k') (ι : L →+* L') (hc : ∀ a, ι (algebraMap k L a) = algebraMap k' L' (s a))
    (V : HPlace k L) (V' : HPlace k' L') (hV : V'.1.comap ι = V.1) (Y : L) (a : k) :
    ValAt V Y a ↔ ValAt V' (ι Y) (s a) := by
  unfold ValAt
  have hm : ∀ z, z ∈ V.1 ↔ ι z ∈ V'.1 := fun z => by rw [← hV]; exact ValuationSubring.mem_comap
  have hv : V.1.valuation (Y - algebraMap k L a) < 1 ↔ V'.1.valuation (ι Y - algebraMap k' L' (s a)) < 1 := by
    rw [← hV, valuation_comap_lt_one_iff₁₂, map_sub, hc]
  rw [hm, hv, map_eq_zero_iff s s.injective]

end
end AdditionalMarkingTuples
end G
end PadicSections

import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.RationalResidue

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace DegreeOnePlaceExpansion

theorem expand {ka K : Type} [Field ka] [Field K] [Algebra ka K] (V : B.HPlace ka K) (hV : V.deg = 1)
    (π : K) (hπ : B.IsUnif V π) (hπ0 : π ≠ 0) (w : K) (hw : w ∈ V.1) (n : ℕ) :
    ∃ (c : ℕ → ka) (wn : K), wn ∈ V.1 ∧ w = ∑ i ∈ Finset.range n, algebraMap ka K (c i) * π ^ i + π ^ n * wn := by
  induction n with
  | zero => exact ⟨fun _ => 0, w, hw, by simp⟩
  | succ n ih =>
    obtain ⟨c, wn, hwn, he⟩ := ih
    obtain ⟨a, ha⟩ := DegreeOnePlaceResidue.res_of_deg_one V hV wn hwn
    have hle : V.1.valuation (wn - algebraMap ka K a) ≤ V.1.valuation π := hπ.2 _ ha
    have hv0 : V.1.valuation π ≠ 0 := by rwa [Ne, Valuation.zero_iff]
    refine ⟨Function.update c n a, (wn - algebraMap ka K a) / π, ?_, ?_⟩
    · rw [← V.1.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ hle zero_le
    · rw [Finset.sum_range_succ, Function.update_self]
      have hs : ∑ i ∈ Finset.range n, algebraMap ka K (Function.update c n a i) * π ^ i =
          ∑ i ∈ Finset.range n, algebraMap ka K (c i) * π ^ i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]
      rw [hs, he]
      field_simp
      ring

end DegreeOnePlaceExpansion
end FunctionFieldLFunctionRoots₂
end G
end PadicSections

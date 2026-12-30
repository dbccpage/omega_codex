import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.InvariantProduct
import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.LetterDifferencesSpan
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitWords.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel B

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) [NeZero (qq X)]
  [Finite X.k] (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k)
  (ht : Idx X.J X.t → Kt)

open Classical in
def NonunitRatioPlace (de : Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) : ValuationSubring Kt :=
  if h : ∃ v : ValuationSubring Kt, v ≠ ⊤ ∧ ∃ i, v.valuation (de (ht i) / ht i) ≠ 1 then
    Classical.choose h else ⊤

theorem nonunitRatioPlace_spec (hL : IsFunField X.k Kt) (hnz : ∀ i, ht i ≠ 0) (de : Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt)
    (hde : de ∉ ScalingGaloisElements X Kt yt ht) :
    NonunitRatioPlace X Kt yt ht de ≠ ⊤ ∧
      ∃ i, (NonunitRatioPlace X Kt yt ht de).valuation (de (ht i) / ht i) ≠ 1 := by
  have hex : ∃ v : ValuationSubring Kt, v ≠ ⊤ ∧ ∃ i, v.valuation (de (ht i) / ht i) ≠ 1 := by
    simp only [ScalingGaloisElements, Set.mem_setOf_eq, not_forall, not_exists] at hde
    obtain ⟨i, hi⟩ := hde
    have hr : de (ht i) / ht i ∉ Set.range (algebraMap X.k Kt) := by
      rintro ⟨c, hc⟩
      apply hi c
      rw [hc, div_mul_cancel₀ _ (hnz i)]
    obtain ⟨v, hv, hv1⟩ := exists_valuation_ne_one_of_notMem_range hL _ hr
    exact ⟨v, hv, i, hv1⟩
  unfold NonunitRatioPlace; rw [dif_pos hex]; exact Classical.choose_spec hex

theorem exists_valuation_ne_one_of_cusp (v : ValuationSubring Kt) (hv : IsCuspValuation X Kt yt Fs ht v) :
    ∃ i, v.valuation (ht i) ≠ 1 := by
  obtain ⟨-, -, -, i, hi⟩ := hv
  refine ⟨i, fun h1 => ?_⟩
  rcases hi with hi | hi
  · exact hi ((v.valuation_le_one_iff _).1 h1.le)
  · apply hi
    rw [← v.valuation_le_one_iff, map_inv₀, h1, inv_one]

theorem digitWordIntValue_eq_natCast_digitWordValue (u : List (Idx X.J X.t → ℕ)) (i : Idx X.J X.t) :
    digitWordIntValue (qq X) u i = (DigitWordValue (qq X) u i : ℤ) := by
  rw [digitWordValue_eq, digitWordIntValue]
  push_cast
  rfl

end

end Hzk
end G
end PadicSections

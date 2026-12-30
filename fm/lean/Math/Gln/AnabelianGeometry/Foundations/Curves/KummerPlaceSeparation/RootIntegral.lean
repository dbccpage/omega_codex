import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.RadicalExtension
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.RamifiedUniquePlace
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.ConjugatePlaces
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.DistinctReductions

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem isUnif_ne_zero₂ {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) {t : L}
    (ht : IsUnif V t) : t ≠ 0 := by
  rintro rfl
  obtain ⟨a, ha⟩ : ∃ a : L, a ∉ V.1 := by
    by_contra h
    push Not at h
    exact V.2.2 (eq_top_iff.2 fun x _ => h x)
  have ha0 : a ≠ 0 := by rintro rfl; exact ha V.1.zero_mem
  have h1 : V.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 ha0)]
    rw [← not_le, V.1.valuation_le_one_iff]; exact ha
  have h2 := ht.2 _ h1
  rw [map_zero] at h2
  have : V.1.valuation a⁻¹ = 0 := le_antisymm h2 zero_le
  rw [Valuation.zero_iff] at this
  exact inv_ne_zero ha0 this

theorem mem_of_pow_eq_algebraMap_of_comap_eq {F F' : Type} [Field F] [Field F'] [Algebra F F'] (A : ValuationSubring F)
    (B : ValuationSubring F') (hB : B.comap (algebraMap F F') = A) {l : ℕ} (hl : 0 < l) {f : F}
    (hf : f ∈ A) {y : F'} (hy : y ^ l = algebraMap F F' f) : y ∈ B := by
  have hfB : algebraMap F F' f ∈ B := by
    have : f ∈ B.comap (algebraMap F F') := by rw [hB]; exact hf
    exact this
  rw [← B.valuation_le_one_iff]
  by_contra h
  push Not at h
  have h2 := one_lt_pow₀ h hl.ne'
  rw [← map_pow, hy] at h2
  exact absurd ((B.valuation_le_one_iff _).2 hfB) (not_le.2 h2)

end G
end PadicSections

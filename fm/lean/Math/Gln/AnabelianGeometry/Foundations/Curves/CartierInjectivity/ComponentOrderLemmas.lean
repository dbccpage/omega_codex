import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.Statements
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.CoefficientOrder
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.TameDifferentialOrder
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.RamificationIndexBound
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.UnramifiedPlaces
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.PlacesInExtensions
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.WildCovers.FunctionFields.PlacesAndForms
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.PowerDecomposition
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusCharacterisation
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.SeriesUniqueness

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V PadicSections.Z

theorem BOrdRegOutF_arith {l e a oy X i : ℤ} (hl0 : 0 < l) (he : 0 < e)
    (hoy : l * oy = e * a) (h : 0 ≤ i * oy + e * X + (e - 1)) :
    0 ≤ l * X + i * a + (l - 1) := by
  have h1 : 0 ≤ l * (i * oy + e * X + (e - 1)) := mul_nonneg hl0.le h
  have h2 : l * (i * oy + e * X + (e - 1)) = e * (l * X + i * a + (l - 1)) + (e - l) := by
    linear_combination i * hoy
  by_contra hneg
  push Not at hneg
  have h3 : e * (l * X + i * a + (l - 1)) ≤ e * (-1) :=
    mul_le_mul_of_nonneg_left (by omega) he.le
  linarith


theorem ne_zero_of_formDivIs {k F : Type} [Field k] [Field F] [Algebra k F] {ω : KaehlerDifferential k F}
    {Z : HDiv k F} (hZ : FormDivIs ω Z) (V : HPlace k F) : ω ≠ 0 := by
  rintro rfl
  have hF : FormIn (-Z - Finsupp.single V 1) (0 : KaehlerDifferential k F) := by
    intro V' t' _
    exact ⟨0, by simp, by simp⟩
  have h0 := (hZ _).1 hF V
  simp at h0; omega

theorem BOrdRegOutF_y {F E : Type} [Field F] [Field E] [Algebra F E] {l : ℕ} (hl : l.Prime)
    {y : E} (hgen : Algebra.adjoin F {y} = ⊤) (hdeg : Module.finrank F E = l) : y ≠ 0 := by
  rintro rfl
  have h1 : Algebra.adjoin F {(0 : E)} ≤ ⊥ :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (Subalgebra.zero_mem _))
  rw [hgen] at h1
  have h2 : (⊥ : Subalgebra F E) = ⊤ := le_antisymm bot_le h1
  have := Subalgebra.bot_eq_top_iff_finrank_eq_one.1 h2
  rw [hdeg] at this
  exact hl.one_lt.ne' this

end G
end PadicSections

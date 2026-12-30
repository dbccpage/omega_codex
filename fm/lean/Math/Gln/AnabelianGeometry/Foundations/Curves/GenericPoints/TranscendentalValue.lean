import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.CanonicalDivisor
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.AlgebraicValues
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteOverRational
import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.Places

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]

theorem transcendental_of_transcendental_placeValue (hF : IsConstantCompositum k L κ F) (P : B.HPlace κ F) (x0 : L) (hx : algebraMap L F x0 ∈ P.1)
    (ht : Transcendental k (vl P (algebraMap L F x0))) : Transcendental k x0 := by
  intro halg
  obtain ⟨c, hc⟩ := hF.1.2.2 x0 halg
  apply ht
  have hv : vl P (algebraMap L F x0) = algebraMap k κ c := by
    rw [← hc]
    show vl P (algebraMap L F (algebraMap k L c)) = _
    rw [hF.2.2.1]
    apply vl_eq_of_isFunField_of_valuation_lt_one hF.2.1
    simp
  rw [hv]
  exact isAlgebraic_algebraMap c

theorem isAlgebraic_adjoin_of_transcendental_placeValue (hF : IsConstantCompositum k L κ F) (P : B.HPlace κ F) (x0 : L) (hx : algebraMap L F x0 ∈ P.1)
    (ht : Transcendental k (vl P (algebraMap L F x0))) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k {x0}) L :=
  KummerReductionSourceData.isAlgebraic_adjoin_of_isFunField hF.1 x0 (transcendental_of_transcendental_placeValue hF P x0 hx ht)

theorem algebraMap_mem_place_of_transcendental_placeValue (hF : IsConstantCompositum k L κ F) (P : B.HPlace κ F) (x0 : L) (hx : algebraMap L F x0 ∈ P.1)
    (ht : Transcendental k (vl P (algebraMap L F x0))) : ∀ f : L, algebraMap L F f ∈ P.1 := by
  obtain ⟨up, hup, -, -⟩ := curveBaseChange_places_holds k L κ F hF
  rcases place_eq_lift_or_contains_base_field hF up hup P with ⟨y, hy⟩ | hoff
  · exfalso
    refine ne_liftedPlace_of_value_not_constant hF up hup P x0 hx ?_ y hy
    rintro ⟨c, hc⟩
    apply ht
    rw [← hc]
    exact isAlgebraic_algebraMap c
  · exact hoff

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections

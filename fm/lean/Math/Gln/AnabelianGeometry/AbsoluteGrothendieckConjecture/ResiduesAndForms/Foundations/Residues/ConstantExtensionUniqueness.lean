import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionTraces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.LinearDisjointness

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section ConstExt

variable {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k']
  [IsAlgClosed k]
  {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]
  {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F']
  [Algebra k' F'] [IsScalarTower k' (RatFunc k') F']

theorem existsUnique_over_thm {ι : F →+* F'} (hι : IsConstExt k k' ι) (V : Place k F) :
    ∃! V' : Place k' F', Over ι V' V := by
  obtain ⟨V', h⟩ := exists_place_over_constExt hι (indep_over hι (disj_basis hι)) V
  exact ⟨V', h, fun W hW => place_over_unique_constExt hι (fun g hg => exists_value_thm V hg)
    (exists_mul_eq_mem_span_range_of_isConstExt hι (disj_basis hι)) hW h⟩

theorem isUnif_over_thm {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'} {V : Place k F}
    (h : Over ι V' V) {t : F} (ht : IsUnif V t) : IsUnif V' (ι t) :=
  isUnif_map_of_over hι (fun g hg => exists_value_thm V hg) (exists_mul_eq_mem_span_range_of_isConstExt hι (disj_basis hι)) h ht

end ConstExt

end AbsoluteGrothendieck.ResiduesAndForms.C.Res

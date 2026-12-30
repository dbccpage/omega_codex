import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionTraces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.DiscretePlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.LinearDisjointness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values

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

theorem placeResidue_over_of_basis {ι : F →+* F'} (hι : IsConstExt k k' ι)
    (hbasis : ∃ (n : ℕ) (b : Module.Basis (Fin n) (RatFunc k) F)
      (b' : Module.Basis (Fin n) (RatFunc k') F'), ∀ i, b' i = ι (b i))
    (hex : ∀ V : Place k F, ∃! V' : Place k' F', Over ι V' V)
    {V' : Place k' F'} {V : Place k F} (h : Over ι V' V) (f : F) :
    placeResidue V' (ι f) = algebraMap k k' (placeResidue V f) := by
  obtain ⟨n, b, b', hb⟩ := hbasis
  exact placeResidue_over_of_trace hι h (fun W' hW' => (hex V).unique hW' h)
    (trace_of_basis hι b b' hb) f (exists_isCut_thm V f)

theorem finsum_of_basis {ι : F →+* F'} (hι : IsConstExt k k' ι)
    (hbasis : ∃ (n : ℕ) (b : Module.Basis (Fin n) (RatFunc k) F)
      (b' : Module.Basis (Fin n) (RatFunc k') F'), ∀ i, b' i = ι (b i))
    (hex : ∀ V : Place k F, ∃! V' : Place k' F', Over ι V' V) (f : F) :
    ∑ᶠ V' : Place k' F', placeResidue V' (ι f) = algebraMap k k' (∑ᶠ V : Place k F, placeResidue V f) :=
  finsum_of_over hι hex f fun _ _ h => placeResidue_over_of_basis hι hbasis hex h f

theorem existsUnique_place_over_of_isConstExt {ι : F →+* F'} (hι : IsConstExt k k' ι) (V : Place k F) :
    ∃! V' : Place k' F', Over ι V' V := by
  obtain ⟨V', hV'⟩ := exists_place_over_constExt hι (indep_over hι (disj_basis hι)) V
  exact ⟨V', hV', fun W hW => place_over_unique_constExt hι (fun g hg => exists_value_thm V hg)
    (exists_mul_eq_mem_span_range_of_isConstExt hι (disj_basis hι)) hW hV'⟩

theorem placeResidue_constExt_of_over {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'} {V : Place k F}
    (h : Over ι V' V) (f : F) : placeResidue V' (ι f) = algebraMap k k' (placeResidue V f) :=
  placeResidue_over_of_basis hι (disj_basis hι) (existsUnique_place_over_of_isConstExt hι) h f

theorem finsum_placeResidue_constExt {ι : F →+* F'} (hι : IsConstExt k k' ι) (f : F) :
    ∑ᶠ V' : Place k' F', placeResidue V' (ι f) = algebraMap k k' (∑ᶠ V : Place k F, placeResidue V f) :=
  finsum_of_basis hι (disj_basis hι) (existsUnique_place_over_of_isConstExt hι) f

end ConstExt

end AbsoluteGrothendieck.ResiduesAndForms.C.Res

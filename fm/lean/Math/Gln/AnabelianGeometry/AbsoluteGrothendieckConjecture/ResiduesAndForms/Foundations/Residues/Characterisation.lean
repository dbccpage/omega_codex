import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.UniformiserResidueOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Uniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.UniformiserDerivativeDlog
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.TraceDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Additivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.CutoffIndependence

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

def residueLinearForm (V : Place k F) : F →ₗ[k] k where
  toFun := placeResidue V
  map_add' := resF_add_eq V
  map_smul' c f := by rw [resF_smul_eq]; rfl

theorem eq_resF_of_regular_exact_dlog [IsAlgClosed k] (V : Place k F) (φ : F →ₗ[k] k)
    (h1 : ∀ f : F, IsRegularAt V f → φ f = 0) (h2 : ∀ g : F, φ (dx k F g) = 0) {t : F}
    (ht : IsUnif V t) (h3 : φ (dx k F t / t) = 1) (f : F) : φ f = placeResidue V f :=
  uniq_eq_of_hyps V φ (residueLinearForm V) h1 h2 (fun _ hf => dlog_resF_eq_zero_of_isRegularAt V hf)
    (fun g => resF_dx_eq_zero V g) ht h3 (placeResidue_dlog_unif_eq_one V ht) f

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res

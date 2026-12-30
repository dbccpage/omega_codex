import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.UniformiserDerivativeDlog
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.UniformiserResidueOne

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section FunField

variable (k : Type*) [Field k] [CharZero k] (F : Type*) [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

variable {k F}

theorem resF_dlog_uniformiser_zpow_mul_unit [IsAlgClosed k] (V : Place k F) {t u : F} (ht : IsUnif V t) (hu : u ∈ V.1)
    (hu1 : V.1.valuation u = 1) (n : ℤ) :
    placeResidue V (dx k F (t ^ n * u) / (t ^ n * u)) = n := by
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, map_zero] at hu1; exact zero_ne_one hu1
  exact resF_dlog_zpow_mul_eq_of_resF_dlog V ht hu0 (placeResidue_dlog_unif_eq_one V ht) (resF_dlog_unit_eq_zero V hu1) n

theorem resF_mul_dlog_uniformiser [IsAlgClosed k] (V : Place k F) {t g : F} (ht : IsUnif V t) {c : k}
    (hc : V.1.valuation (g - algebraMap k F c) < 1) :
    placeResidue V (g * dx k F t / t) = c :=
  resF_mul_dlog_eq_of_resF_dlog_eq_one V (fun _ hf => dlog_resF_eq_zero_of_isRegularAt V hf) ht hc
    (placeResidue_dlog_unif_eq_one V ht)

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res

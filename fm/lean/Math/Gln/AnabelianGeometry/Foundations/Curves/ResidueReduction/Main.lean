import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.DerivationCommutes
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.FibreStatement
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.EmptyFibre
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.Fibre
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.GeneralCase

noncomputable section

namespace PadicSections.G.Mv

theorem r2_of (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) : R2 :=
  PadicSections.G.ReductionDerivationResidue.r2_sk (PadicSections.G.ReductionOfDerivation.dr2_of hDe2)
    (PadicSections.G.ResidueReductionFibre.rs2_sk hDe2 hCa0 PadicSections.G.PlaceValueFibre.fib_of (PadicSections.G.ResidueEmptyFibre.emptyFibre_of_premises hDe2 hCa0)
      PadicSections.G.GeneralCase.core_of)

end PadicSections.G.Mv

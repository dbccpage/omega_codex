import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.ResidueFormula02

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem vx_of_de2_ca0_rs_ra (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hRs : ResidueStatement) (hRa : PlaceDivisorFifthStatement) : LocalEquationAuxiliaryA := localEquationAuxiliaryA_of hDe2 hCa0 hRs hRa

end PadicSections.G.Mv

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.GaloisInvariance
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.Statement
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

theorem correspondenceEquivariance_of_automorphismProperties (hAu0 : CurveAutomorphismProperties) (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hAc : PlaceDivisorThirdStatement) (hJR : CurveWithFormFifthStatement) (hJ8 : J8)
    (hSrA : SrA) (hSrB : SrB) : SrG :=
  correspondenceEquivariance_of_source_target_galois (sourceAutEquivariance_of_premises hAu0 hDe2 hSrA hSrB) (targetAutEquivariance_of_premises hAu0 hDe2 hSrA hSrB)
    (galoisEquivariance_of_premises hDe2 hCa0 hAc hJR hJ8)

theorem correspondenceEquivariance_of_existence (hSrA : SrA) (hSrB : SrB) : SrG :=
  correspondenceEquivariance_of_automorphismProperties curveAutomorphismProperties_holds derivationStatementTwo_holds (cartierOperatorStatement_of_derivation derivationStatementTwo_holds) JacobianConstruction.ac ThetaVarieties.jR_holds JacobianConstruction.j8 hSrA hSrB

end PadicSections.G.Mv

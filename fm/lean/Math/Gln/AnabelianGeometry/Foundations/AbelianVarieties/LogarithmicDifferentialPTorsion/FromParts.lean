import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.DifferentialEquation

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem logDifferentialPTorsion_of_liftedDependenceRelation (hDe : DerivationStatement) (hCd : CurveDerivationStatementB) (hJ6 : J6) (hJp : RationalSpanStatement) (hPv : PlaceDivisorSecondStatement)
    (hL : ExistsClosedFieldGenericPoints) (hWB : PointFieldsLinearlyDisjoint) (hC1a : ExistsCurveDataLinearIndependent) (hC1b : IndependentFormsValueMatrixInvertible)
    (hE0 : ExistsLiftedDependenceRelation) : T8a :=
  logDifferentialPTorsion_of_dlogDecomposition hDe hL hWB (existsDlogDecomposition_of_curveDataDetNeZero hCd (WC1_of hC1a hC1b))
    (WD_of (WD0_of hJ6) (WD3_of hJp hPv)) (existsDerivedRelationCoefficients_of_liftedRelation hE0)

end PadicSections.G.Mv

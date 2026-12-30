import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelDescent.GroupsAgree
import Gln.AnabelianGeometry.Foundations.Curves.ModelDescent.Span
import Gln.AnabelianGeometry.Foundations.Curves.ModelDescent.RationalPoint

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem curveFormAuxiliaryA_of_derivation (hRa : PlaceDivisorFifthStatement) (hPv : PlaceDivisorSecondStatement) (hCf : CurveWithFormSecondClause) (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) : CurveFormAuxiliaryA :=
  CurveDescentToBase.curveFormAuxiliaryA_of_curveModel (RationalPointExistence.dnPt_of hDe hDe2 hCf hPv)
    (RationalPointSpanModel.curveModelAtRationalPoint_of (RationalPointSpanProof.spanAtRationalPoint_of hRa hPv))
    (DivisorFieldAgreement.dnE_of (DivisorFieldComparison.dnGl_of hRa hPv) (DivisorFieldComparison.divisorFieldsAgree_of hRa hPv))
    ConstantFieldComparison.dnR

end PadicSections.G.Mv

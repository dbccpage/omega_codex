import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCover.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCover.FixedFunctions
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCover.Unramified

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem unramifiedGaloisIsCover_of (hEx2 : CurveMapExistence) (hPv : PlaceDivisorSecondStatement) (hGv : GenericValuesStatement) (hMp0 : FunctionFieldMapProperties) (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) : UnramifiedGaloisIsCover :=
  unramifiedGaloisIsCover_of_parts hEx2 fixedFunctionDescendsInCover_of (coverPreservesUniformizers_of hPv hGv hMp0 hDe hDe2)

end PadicSections.G.Mv

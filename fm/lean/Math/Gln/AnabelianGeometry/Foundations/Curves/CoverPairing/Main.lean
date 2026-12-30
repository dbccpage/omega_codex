import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.ReductionToCover
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.CoverCase
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.Main
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.CharacterParts
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.CartierInjective
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.EigenspaceCorrespondence
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.NormScaling

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem fPr_of (hKd0 : CoverDifferentialsFirstProperty) (hKd1 : CoverDifferentialsSecondProperty) (hKd2 : CoverDifferentialsThirdProperty) (hKsE : KsE) (hPPk : PPk) (hKta : Kta)
    (hKtb : Ktb) (hKtd : Ktd) (hKtf : Ktf) (hKtj : Ktj) (hNoc : Noc) (hNod : Nod) (hAu0 : CurveAutomorphismProperties)
    (hCa0 : CartierOperatorStatement) (hRd1 : CurvePairFirstProperty) (hRy : NoExactFormProperty) : FPr := by
  have hYK : CoverMapGenericPoints := yk_of_kt_noc_nod hKta hKtb hKtd hKtf hKtj hNoc hNod
  have hOdL : OdL := ordinarity_glue (ramanujanDecomposition_odC (ramanujanPartCartierDecomposition_of hAu0 hCa0))
    (ordinarity_odB hYK (dict_of_kd1_ca0 hKd1 hCa0) hCa0 nrm_holds₃)
  exact fPr_of_dotProductNormCover (dotProductNormCover_of_odL_lemmas hOdL hKd0 hKd1 hKd2 hKsE hPPk hKta hKtb hKtd hKtf hKtj hNoc
    hNod hAu0 hCa0 hRd1 hRy)

end PadicSections.G.Mv

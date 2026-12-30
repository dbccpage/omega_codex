import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.CoverAssembly
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.ReductionToPairing
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.PairingAssembly
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.CharacterPowers
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Part02
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.EigenformProjection
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Part04
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.EigenspaceCorrespondence
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.Injectivity
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismMultiples.Main

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem dotProductNormCover_of_odL_lemmas (hOdL : OdL) (hKd0 : CoverDifferentialsFirstProperty) (hKd1 : CoverDifferentialsSecondProperty) (hKd2 : CoverDifferentialsThirdProperty) (hKsE : KsE) (hPPk : PPk)
    (hKta : Kta) (hKtb : Ktb) (hKtd : Ktd) (hKtf : Ktf) (hKtj : Ktj) (hNoc : Noc) (hNod : Nod)
    (hAu0 : CurveAutomorphismProperties) (hCa0 : CartierOperatorStatement) (hRd1 : CurvePairFirstProperty) (hRy : NoExactFormProperty) : DotProductNormCover := by
  have hYK : CoverMapGenericPoints := yk_of_kt_noc_nod hKta hKtb hKtd hKtf hKtj hNoc hNod
  exact dotProductNormCover_of_covP_nrmZ (cartierInjectiveOffSection_of hYK hRd1 hRy hKtd hCa0) hOdL
    (coverPairingProperty_of hKd0 hKd2 hKsE hPPk
      (coverPairingOnTwoCovers_of hYK hKtb pullbackClassDependsOnClass_holds (nonzeroIsotypicCharacterExists_of hAu0) characterRootsArePowers_holds coverPairing_lemma1
        (prB_of_dict_au0_ca0_ksE (dict_of_kd1_ca0 hKd1 hCa0) hAu0 hCa0 hKsE)))
    nrmZ_holds

end PadicSections.G.Mv

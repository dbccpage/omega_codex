import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.CoverReduction
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.CoverAssembly
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.EigenvectorReduction
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Eigenvector
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.EigenvectorClass
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.Main
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.CharacterParts
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.CartierInjective
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.Injectivity
import Gln.AnabelianGeometry.Foundations.Curves.TameCoverForms.KodairaSpencerVanishing
import Gln.AnabelianGeometry.Foundations.Curves.TameCoverForms.Main
import Gln.AnabelianGeometry.Foundations.Curves.TameCoverForms.GenericPointTwist
import Gln.AnabelianGeometry.Foundations.Curves.TameCoverForms.Rationality
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Part02
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismMultiples.Main

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem fMo_of (hSp4 : BicanonicalAuxiliaryB) (hY1 : Y1) (hOrY : OrY) (hRy : NoExactFormProperty) (hRd1 : CurvePairFirstProperty) (hPair0 : Pair0)
    (hTwE : FrobeniusTwistExistence) (hTwC : TwistedCurveStatement) (hTwP : TwP) (hCst : Cst) (hKd0 : CoverDifferentialsFirstProperty) (hKd1 : CoverDifferentialsSecondProperty) (hKd2 : CoverDifferentialsThirdProperty)
    (hKsE : KsE) (hCurveDifferentialProperty : CurveDifferentialProperty) (hSrA : SrA) (hSrB : SrB) (hMp0 : FunctionFieldMapProperties) (hDe : DerivationStatement) (hAu0 : CurveAutomorphismProperties)
    (hCa0 : CartierOperatorStatement) (hKta : Kta) (hKtb : Ktb) (hKtd : Ktd) (hKtf : Ktf) (hKtj : Ktj) (hNoc : Noc)
    (hNod : Nod) (hRa : PlaceDivisorFifthStatement) (hJ5 : J5) : FMo := by
  have hYK : CoverMapGenericPoints := yk_of_kt_noc_nod hKta hKtb hKtd hKtf hKtj hNoc hNod
  have hdictionary : CoverEigenDictionary := dict_of_kd1_ca0 hKd1 hCa0
  have hOdL : OdL := ordinarity_glue (ramanujanDecomposition_odC (ramanujanPartCartierDecomposition_of hAu0 hCa0))
    (ordinarity_odB hYK hdictionary hCa0 nrm_holds₃)
  have hCartierInjectiveOffSection : CartierInjectiveOffSection := cartierInjectiveOffSection_of hYK hRd1 hRy hKtd hCa0
  have hStableSubspaceCoverConsequence : StableSubspaceCoverConsequence := stableSubspaceCoverConsequence_of hYK hdictionary hKsE hCa0 stableSubspaceHasEigenvector_holds (divisorCutByEigenfunction_of coverPairing_lemma1)
  have hCartierStableSubspaceExists : CartierStableSubspaceExists := covH1_of_covZ2_raX hPair0 hTwE hTwC hTwP hCst hKd0 hDe hCurveDifferentialProperty hSrA hSrB hAu0 hCa0
    (covZ2_of_kd1_kd2_ksE_mp0 hKd1 hKd2 hKsE hMp0) (raX_of_ra_j5 hRa hJ5) (genericPlaceOverFrobeniusTwist_of hTwP hMp0)
  have hCoverEigenformProperty : CoverEigenformProperty := covH_of_covH1_covH2 hKd0 hKd2 hCartierStableSubspaceExists hStableSubspaceCoverConsequence
  exact fMo_of_nonMaximalModulusCover hSp4 hY1 hOrY hRy hYK (nonMaximalModulusCover_of_covH_nrm hCartierInjectiveOffSection hOdL hCoverEigenformProperty nrm_holds₃)

end PadicSections.G.Mv

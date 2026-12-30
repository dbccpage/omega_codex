import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.FrobeniusData
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.QuadraticExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.BrauerDataLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.MatchingUnderInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.TwistByHeckeCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.SupercuspidalWeakInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.GaloisStepData
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.MackeyFormula

namespace DworkFamily
theorem bdAll (de : PolarisedDeformation.K.DescentAlongOneStep) (up : PolarisedDeformation.K.Up) (lo : PolarisedDeformation.K.Lo) (gt : PolarisedDeformation.K.InertialTypeCompatibility) (hat : PolarisedDeformation.K.At) (dn : TotallyRealFunctoriality.Down)
    (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts)
    (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF) (quad : AutomorphicTensorProduct.Quad) (fl : PolarisedDeformation.K.Fl) (wo : AutomorphicRepresentationsGL.T.WtOps) (I : AutomorphicTensorProduct.In)
    (hA : SolubleTowers.MtA) (ar : SolubleTowers.ArtinReciprocityForCharacters) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM)
    (fc : ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K], PolarisedDeformation.Fd K → ∃ _ : NumberField.IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K)
    (px : BaseChangeAndInduction.PoleOrderAtOneComparison) (x2 : TotallyRealFunctoriality.X2) (hs : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hr : LocalLanglandsCorrespondence.RecS) (hw : WeilCharacterSupport.WeilCharacterOfCharacter) (hi : WeilCharacterSupport.CuspidalSupportCharacterInjective) (hR : WeilDeligneTheory.T.Rec)
    (RT : LocalLanglandsCorrespondence.ReciprocityTransport) (LG : BaseChangeAndInduction.GammaComparisonOverExtensions) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (ss : BrauerDescentLocalParameters.SameRefl) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) :
    TowerDescent₂ ∧ DescentFromBiquadraticCM ∧ QuadraticStepRamification ∧ NilpotentDescent ∧ Desc := by
  have dt : TowerDescent₂ := towerDescent_of_steps de up lo gt hat
  have nd : NilpotentDescent := nilpotentDescent_of_towerDescent dt
  have hI : BrauerGaloisStep.MtI := BrauerGaloisStep.mtI I
  refine ⟨dt, descF dn hat smo wops bcw gl ex ibc pl sf, quadR quad fl, nd, ?_⟩
  exact desc nd wo hA hI (BrauerGaloisStep.pair nd px hat I ar hA hI)
    (BrauerGaloisStep.suP (unrSph gl) x2 hat gl ex nd hs hr hw hi hR) (BrauerGaloisStep.splitInductionSupercuspidal_of_inputs x2 hs I RT) (BrauerGaloisStep.tw gl ar)
    (inducedInfinitesimalChar_of_functionalEquation LG gl FE ss G MS) lo ar ai fc
end DworkFamily

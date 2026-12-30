import Gln.Functoriality.Statements.Statements.AdmissibleFields.ComplexPlaces
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.TotallyRealExtensionSteps
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.TensorProducts
import Gln.Functoriality.SmallRank.Assembly.CMFields.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.ModelStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.CuspFormStatement
open NumberField
namespace AdmissibleField
open CharactersWithLocalConditions SolubleTowers SolubleTowers.N
def T4A : Prop := ∀ (K : Fld) [NumberField K], Adm K → ∀ π : AutomorphicRepresentationsGL.UC K, CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π
structure Prerequisites₂ : Prop where
  O : TotallyRealFunctoriality.Open
  I : AutomorphicTensorProduct.In
  Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists
  smf : TotallyRealFunctoriality.SmallExponentRigidity
  dict : TotallyRealFunctoriality.IsobaricUnitaryDecomposition
  recS : LocalLanglandsCorrespondence.RecS
  recT : LocalLanglandsCorrespondence.ReciprocityTransport
  exT : LocalLanglandsCorrespondence.ExT
  hx : TotallyRealFunctoriality.MbX
  mb : TensorProductLocalParameters.StrongMultiplicityOnePair
  t1 : AutomorphicTensorProduct.T1
  cmFirstTheorem : TotallyRealFunctoriality.SatakeTensorOverCMFields
  uni : CMBaseChange.Uni
  h90 : CMBaseChange.PrincipalSeriesOverTower
  w2 : CMBaseChange.W2I
  hy : TotallyRealFunctoriality.TemperednessDescent.Hy
  cx : TotallyRealAndCMFunctoriality.FunctorialityTheorems
  twF : TwF
  cmp : Cmp
  qe : SplitImaginaryQuadraticExists₂
  art : ArtinReciprocityForCharacters
  xH : FiniteOrderCharactersWithComponents
  xG : GaloisCharactersWithGivenValues
  mA : MtA
  mB : MtB
  v1 : VirtualIrreducibleCuspidal
  vg : VAg
  xU : ExU
  monI : MonomialRepresentationOfCocycle
  mtE : MtE
  brQ : BrauerInductionGalois
  ac : CyclicInductionAndBaseChange
  arthur_clozel_induction_baseChange : ComplexCyclicInductionAndBaseChange
  nonunitaryCyclicTransfer : NonUnitaryIsobaricCyclicTransfer
  auxiliaryInput : CyclicTransferInfinitesimalCharacters
  inftc : InfCharTensorTotallyComplex
  infta : InfCharTensorAdmissible
  bct : BCt
  assembled_auxiliary_statement : TPc
  tpt : TensorProductsOverTowers
  tpu : TPu
  c4 : C4g
  tpall : TemperedAtSphericalPlaces₂
  core : UnitaryConverseTheorem.SolubleBaseChangeInduction.Core
  wXa : WXa
  wXb : WXb
  wXt : WXt
  automorphicTransferInputs_holds : AutomorphicTransferInputs
  model₂ : ModelsInAlgClosure
  plD : PlaceDictionary₃
  ab : ContragredientTransport
  inf0 : ArtinInfinityTypeOfMatching
  ws : WsA
  xw : ExactLiftsAreWeakLifts
  syA : SyA
  recSp : SpanningFamilyReciprocity
  globL : LocalExtensionGlobalisation
  spt : FamilySpansTotallyComplex
  xv : VirtualRealizationExact
  ex : ExactTransferSolubleClosure
  ew : WeakTransferSolubleClosure
  mx : ExactTransferTotallyRealCompositum
  mw : WeakTransferTotallyRealCompositum
  aa : StrongArtinAdmissible
  am : StrongArtinRadical
  t3n : T3n
  baseChange_of_isobaric_sums : BCn
  second_assembled_auxiliary_statement : TPa
  nn : NonNormal
  ta : TensorAll
  t4A : T4A
  k67 : CyclicBaseChange.TemperedAERankLeSixOrSevenWithCharacter
  nonunitaryTensor : CyclicBaseChange.NonunitaryTensorAtSplitPrincipalSeries
  sh0 : CyclicBaseChange.ExtremalShiftBound
  sym : CyclicBaseChange.Sym
  sh : CyclicBaseChange.Sh
  exponentDictionary₂ : CyclicBaseChange.ExponentDictionary
  jacS : CyclicBaseChange.StrictJacquetExponentCongruence
  jacT : CyclicBaseChange.JacquetCasselmanTemperednessCriterion
  parU : RamanujanSelberg.UnramifiedParameterSatakeMatch
  jacB : RamanujanSelberg.JacquetTemperedCasselmanBound
  jacU : RamanujanSelberg.UnitaryJacquetSupportExponentZero
end AdmissibleField

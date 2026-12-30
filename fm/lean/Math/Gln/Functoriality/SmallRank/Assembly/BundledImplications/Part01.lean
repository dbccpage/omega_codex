import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
set_option backward.isDefEq.respectTransparency false
namespace BundledImplications
structure A2 : Prop where
  ga1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary
  intL : _root_.ArtinSatoTate.GodementJacquetLFunction₂
  inn : _root_.AutomorphicTensorProduct.In
  gl2 : _root_.GT.Main
  smf : _root_.TotallyRealFunctoriality.SmallExponentRigidity
  gal : _root_.PolarisedDeformation.GaloisRepresentationAtSplitPlace
  att : _root_.PolarisedDeformation.K.At
  basicInputs : _root_.PolarisedDeformation.ChainHypotheses
  inp : _root_.LocalLanglandsCorrespondence.GlobalFamilyInputs
  op : _root_.TotallyRealFunctoriality.Open
  supercuspidalCorrespondence₃ : _root_.AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists
  tensor : _root_.TensorProductLocalParameters.T2 ∧ _root_.TotallyRealFunctoriality.SatakeTensorOverCMFields
  cx : _root_.TotallyRealAndCMFunctoriality.FunctorialityTheorems
  b3 : _root_.RamanujanSelberg.B3
  jacB : _root_.RamanujanSelberg.JacquetTemperedCasselmanBound
  thmC : _root_.RamanujanSelberg.TotallyRealFunctorialityTheorem
  parU : _root_.RamanujanSelberg.UnramifiedParameterSatakeMatch
  onePar : ∀ [Fact _root_.AutomorphicRepresentationsGL.CharCusp] (x : _root_.WeilDeligneTheory.Pt), _root_.AutomorphicRepresentationsGL.Cusp.par x (_root_.AutomorphicRepresentationsGL.Hecke.one x.k).cusp = ({((_root_.WeilDeligneTheory.trivialIrreducibleWeilCharacter x.k x.P, 0), 0)} : _root_.WeilDeligneTheory.Par x)
  allRankTwoTempered₂ : ∀ {K : Type} [Field K] [NumberField K], _root_.NumberField.IsTotallyReal K ∨ _root_.NumberField.IsCMField K → _root_.GT.AllRankTwoTempered K
  fourfoldConjunction : ∀ (F : Type) [Field F] [NumberField F] [_root_.NumberField.IsTotallyReal F], _root_.RamanujanSelberg.R2 F ∧ _root_.RamanujanSelberg.R3' F ∧ _root_.RamanujanSelberg.R4 F ∧ _root_.RamanujanSelberg.R3u F
theorem a2_of_ga1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.BundledImplications.A2 := fun h =>
  { ga1 := h
    intL := _root_.ModusPonensForm.ArtinDedekindSatoTate.intL h
    inn := _root_.ModusPonensForm.tensorProduct_hypotheses_of h
    gl2 := _root_.ModusPonensForm.ConditionalTransfers.mainCoh h
    smf := _root_.ModusPonensForm.ConditionalTransfers.smfCoh h
    gal := _root_.ModusPonensForm.galois_representation_property_of h
    att := _root_.ModusPonensForm.lifting_auxiliary_second_of h
    basicInputs := _root_.ModusPonensForm.lifting_hypotheses_bundle_of h
    inp := _root_.ModusPonensForm.LL.LocalLanglandsConsequences.inp h
    op := _root_.ModusPonensForm.LL.LocalLanglandsConsequences.op h
    supercuspidalCorrespondence₃ := _root_.ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ h
    tensor := _root_.ModusPonensForm.LL.LocalLanglandsConsequences.tensor h
    cx := _root_.ModusPonensForm.main_theorem_of_hypothesis h
    b3 := _root_.ModusPonensForm.ConditionalMainTheorem.b3 h
    jacB := _root_.ModusPonensForm.ConditionalMainTheorem.jacB h
    thmC := _root_.ModusPonensForm.ConditionalMainTheorem.main h
    parU := _root_.ModusPonensForm.ConditionalMainTheorem.parU h
    onePar := fun x => _root_.ModusPonensForm.ArtinDedekindSatoTate.ParameterLemmas₂.one_par h x
    allRankTwoTempered₂ := fun t => _root_.ModusPonensForm.ConditionalTransfers.allRankTwoTempered_holds h t
    fourfoldConjunction := fun F _ _ _ => _root_.ModusPonensForm.ConditionalMainTheorem.conditional_inputs_conjunction F h }
end BundledImplications
theorem BundledImplications.K.ga1 (h : _root_.BundledImplications.A2) : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary := h.ga1
theorem BundledImplications.K.AuxiliaryResults.intL (h : _root_.BundledImplications.A2) : _root_.ArtinSatoTate.GodementJacquetLFunction₂ := h.intL
theorem BundledImplications.K.tensorProduct_hypotheses_of (h : _root_.BundledImplications.A2) : _root_.AutomorphicTensorProduct.In := h.inn
theorem BundledImplications.K.CohomologicalTemperedness.mainCoh (h : _root_.BundledImplications.A2) : _root_.GT.Main := h.gl2
theorem BundledImplications.K.CohomologicalTemperedness.smfCoh (h : _root_.BundledImplications.A2) : _root_.TotallyRealFunctoriality.SmallExponentRigidity := h.smf
theorem BundledImplications.K.galois_representation_property_of (h : _root_.BundledImplications.A2) : _root_.PolarisedDeformation.GaloisRepresentationAtSplitPlace := h.gal
theorem BundledImplications.K.lifting_auxiliary_second_of (h : _root_.BundledImplications.A2) : _root_.PolarisedDeformation.K.At := h.att
theorem BundledImplications.K.lifting_hypotheses_bundle_of (h : _root_.BundledImplications.A2) : _root_.PolarisedDeformation.ChainHypotheses := h.basicInputs
theorem BundledImplications.K.LL.LocalLanglandsResults.inp (h : _root_.BundledImplications.A2) : _root_.LocalLanglandsCorrespondence.GlobalFamilyInputs := h.inp
theorem BundledImplications.K.LL.LocalLanglandsResults.op (h : _root_.BundledImplications.A2) : _root_.TotallyRealFunctoriality.Open := h.op
theorem BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle (h : _root_.BundledImplications.A2) : _root_.AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := h.supercuspidalCorrespondence₃
theorem BundledImplications.K.LL.LocalLanglandsResults.tensor (h : _root_.BundledImplications.A2) : _root_.TensorProductLocalParameters.T2 ∧ _root_.TotallyRealFunctoriality.SatakeTensorOverCMFields := h.tensor
theorem BundledImplications.K.main_theorem_of_hypothesis (h : _root_.BundledImplications.A2) : _root_.TotallyRealAndCMFunctoriality.FunctorialityTheorems := h.cx
theorem BundledImplications.K.BundledLowRankResults.b3 (h : _root_.BundledImplications.A2) : _root_.RamanujanSelberg.B3 := h.b3
theorem BundledImplications.K.BundledLowRankResults.jacB (h : _root_.BundledImplications.A2) : _root_.RamanujanSelberg.JacquetTemperedCasselmanBound := h.jacB
theorem BundledImplications.K.BundledLowRankResults.main (h : _root_.BundledImplications.A2) : _root_.RamanujanSelberg.TotallyRealFunctorialityTheorem := h.thmC
theorem BundledImplications.K.BundledLowRankResults.parU (h : _root_.BundledImplications.A2) : _root_.RamanujanSelberg.UnramifiedParameterSatakeMatch := h.parU
theorem BundledImplications.K.AuxiliaryResults.AuxiliaryParameter.one_par (h : _root_.BundledImplications.A2) [Fact _root_.AutomorphicRepresentationsGL.CharCusp] (x : _root_.WeilDeligneTheory.Pt) :
    _root_.AutomorphicRepresentationsGL.Cusp.par x (_root_.AutomorphicRepresentationsGL.Hecke.one x.k).cusp = ({((_root_.WeilDeligneTheory.trivialIrreducibleWeilCharacter x.k x.P, 0), 0)} : _root_.WeilDeligneTheory.Par x) := h.onePar x
theorem BundledImplications.K.CohomologicalTemperedness.allRankTwoTempered_of_bundle (h : _root_.BundledImplications.A2) {K : Type} [Field K] [NumberField K] (t : _root_.NumberField.IsTotallyReal K ∨ _root_.NumberField.IsCMField K) :
    _root_.GT.AllRankTwoTempered K := h.allRankTwoTempered₂ t
theorem BundledImplications.K.BundledLowRankResults.totallyReal_results_of_bundle (F : Type) [Field F] [NumberField F] [_root_.NumberField.IsTotallyReal F] (h : _root_.BundledImplications.A2) :
    _root_.RamanujanSelberg.R2 F ∧ _root_.RamanujanSelberg.R3' F ∧ _root_.RamanujanSelberg.R4 F ∧ _root_.RamanujanSelberg.R3u F := h.fourfoldConjunction F

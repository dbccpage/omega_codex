import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part02
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.Q
include hGA1 hCoh hCRe in
open DworkFamily.F AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.Q.fontaineMazur_incongruent_case (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.Q.FontaineMazurIncongruentCase :=
  have h := hCoh
  have O : TotallyRealFunctoriality.Open := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (BundledImplications.K.LL.LocalLanglandsResults.op hGA1.toA2)) h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1.toA2)
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (BundledImplications.K.lifting_hypotheses_bundle_of hGA1.toA2)) h
  have dT : DescTC := descTC ((BundledImplications.D.P1.secondTowerDescentImplication hGA1.p1 hCRe) s)
  have dC : GaloisAutomorphicDescent := galoisAutomorphicDescent_holds dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : BiquadraticCMDescent := biquadraticCMDescent_of_inputs O.op4.op1.dn ((BundledImplications.D.P1.galoisZeroImplication hGA1.p1) s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWc := automorphy_prime_switch_of_lifting ((BundledImplications.D.P1.secondLiftImplication hGA1.p1 hCRe) s) ((BundledImplications.D.P1.automorphyLiftingSplit hGA1.p1 hCRe) s) ((BundledImplications.D.P1.galoisZeroImplication hGA1.p1) s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : InitialDataIncongruent := step0c1 DworkFamily.Z.existsSplitPrime_holds omNegS cycTwrS
    (psiExS DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    bigl bigWe_of normMemPowersSquarefree_holds (modulus_choice_incongruent (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂))
  fontaine_mazur_reduction_assembly DworkFamily.G.fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_of_big_monodromy_Fq (residualMatchAnyImage_of_hilbert_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT
    dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable fqn s0
end DworkFamily.Q
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.Q
include hGA1 hCoh hCRe in
open DworkFamily.F AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.Q.fontaineMazurConsecutive_caseTwo_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.Q.FontaineMazurCongruentCase :=
  have h := hCoh
  have O : TotallyRealFunctoriality.Open := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (BundledImplications.K.LL.LocalLanglandsResults.op hGA1.toA2)) h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1.toA2)
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (BundledImplications.K.lifting_hypotheses_bundle_of hGA1.toA2)) h
  have dT : DescTC := descTC ((BundledImplications.D.P1.secondTowerDescentImplication hGA1.p1 hCRe) s)
  have dC : GaloisAutomorphicDescent := galoisAutomorphicDescent_holds dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : BiquadraticCMDescent := biquadraticCMDescent_of_inputs O.op4.op1.dn ((BundledImplications.D.P1.galoisZeroImplication hGA1.p1) s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWc := automorphy_prime_switch_of_lifting ((BundledImplications.D.P1.secondLiftImplication hGA1.p1 hCRe) s) ((BundledImplications.D.P1.automorphyLiftingSplit hGA1.p1 hCRe) s) ((BundledImplications.D.P1.galoisZeroImplication hGA1.p1) s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : InitialDataCongruent := step0c2 DworkFamily.Z.existsSplitPrime_holds omNegS cycTwrS
    (psiExS DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    bigl bigWe_of normMemPowersSquarefree_holds (modulus_choice_congruent (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂))
  fontaineMazur_congruent_reduction DworkFamily.G.fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_structure_congruent geometric_detClass_trivial (residualRealisationCongruent_of_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT
    dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable fqn rational_rep_detClass_trivial (familyDetClassTrivial_of_fermatDetIsNthPower (fermat_det_isNthPower TotallyRealModularity.chebotarevDegreeOne_holds)) s0
include hGA1 hCoh hCRe in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.Q.fontaineMazurConsecutive_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.FontaineMazurPrimeRank₂ :=
  fontaineMazur_of_two_cases ((BundledImplications.D.BundledDworkFamilyAutomorphy.Q.fontaineMazur_incongruent_case hGA1 hCoh hCRe) s) ((BundledImplications.D.BundledDworkFamilyAutomorphy.Q.fontaineMazurConsecutive_caseTwo_of_spec hGA1 hCoh hCRe) s) fina
end DworkFamily.Q
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.X
open DworkFamily.F
include hGA1 hCoh hCRe in
open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.X.fontaineMazurOddResidueDegree_of_spec_of_lifting (s : UnitaryTraceFormula.TwistedSpectralExpansion) (liftM : AutomorphyLifting.X.LiftM) : DworkFamily.X.FontaineMazurOddResidueDegree :=
  have h := hCoh
  have O : TotallyRealFunctoriality.Open := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (BundledImplications.K.LL.LocalLanglandsResults.op hGA1.toA2)) h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1.toA2)
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (BundledImplications.K.lifting_hypotheses_bundle_of hGA1.toA2)) h
  have dT : AutomorphyTowerDescentRegular := automorphyTowerDescentRegular_of_DeT0_of_Up ((BundledImplications.D.P1.secondTowerDescentImplication hGA1.p1 hCRe) s) lifting_auxiliary_third_holds
  have dC : DescCW := descCW dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : AutomorphyBiquadraticDescentRegular := automorphyBiquadraticDescentRegular_of_weakBaseChange O.op4.op1.dn ((BundledImplications.D.P1.galoisZeroImplication hGA1.p1) s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWw := primeSwitchRegular_of_lifting liftM ((BundledImplications.D.P1.automorphyLiftingSplit hGA1.p1 hCRe) s) ((BundledImplications.D.P1.galoisZeroImplication hGA1.p1) s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : InitialReductionRegular := step0w2 DworkFamily.Z.existsSplitPrime_holds DworkFamily.Z.omNeg DworkFamily.Z.cycTwr
    (DworkFamily.Z.psiEx_of DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    (exists_primes_with_order_divisible (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) bigl (DworkFamily.T.inducedRepIrreducibleAdequate_of_adequacy PolarisedDeformation.H.adequate₂)
  fontaineMazurOddResidueAssembly_holds DworkFamily.G.fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_of_big_monodromy_Fq (residualMatchAnyImage_of_hilbert_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw
    dC dT dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable s0
include hGA1 hCoh hCRe in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.X.fontaineMazurCompatibleSystem_of_spec_of_lifting (s : UnitaryTraceFormula.TwistedSpectralExpansion) (liftM : AutomorphyLifting.X.LiftM) : DworkFamily.X.FontaineMazurSystemOddPrimeRank :=
  DworkFamily.X.fontaineMazurCompatibleSystem_of_oddResidueDegree ((BundledImplications.D.BundledDworkFamilyAutomorphy.X.fontaineMazurOddResidueDegree_of_spec_of_lifting hGA1 hCoh hCRe) s liftM)
include hGA1 hCoh hCRe in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.X.fontaineMazurCompatibleSystem_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.X.FontaineMazurSystemOddPrimeRank := (BundledImplications.D.BundledDworkFamilyAutomorphy.X.fontaineMazurCompatibleSystem_of_spec_of_lifting hGA1 hCoh hCRe) s ((BundledImplications.D.P1.liftingMonodromy hGA1.p1 hCRe) s)
end DworkFamily.X
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.X
open DworkFamily.F DworkFamily.Q
include hGA1 hCoh hCRe in
open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.X.fontaineMazurRegularFirstCase_of_hypothesis (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.X.FontaineMazurRegularFirstCase :=
  have h := hCoh
  have O : TotallyRealFunctoriality.Open := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (BundledImplications.K.LL.LocalLanglandsResults.op hGA1.toA2)) h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1.toA2)
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (BundledImplications.K.lifting_hypotheses_bundle_of hGA1.toA2)) h
  have dT : AutomorphyTowerDescentRegular := automorphyTowerDescentRegular_of_DeT0_of_Up ((BundledImplications.D.P1.secondTowerDescentImplication hGA1.p1 hCRe) s) lifting_auxiliary_third_holds
  have dC : DescCW := descCW dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : AutomorphyBiquadraticDescentRegular := automorphyBiquadraticDescentRegular_of_weakBaseChange O.op4.op1.dn ((BundledImplications.D.P1.galoisZeroImplication hGA1.p1) s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWw := primeSwitchRegular_of_lifting ((BundledImplications.D.P1.liftingMonodromy hGA1.p1 hCRe) s) ((BundledImplications.D.P1.automorphyLiftingSplit hGA1.p1 hCRe) s) ((BundledImplications.D.P1.galoisZeroImplication hGA1.p1) s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : InitialReductionRegularCaseOne := initialReductionRegularCaseOne_of_inputs DworkFamily.Z.existsSplitPrime_holds omNegS cycTwrS
    (psiExS DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    bigl bigWe_of normMemPowersSquarefree_holds (modulus_choice_incongruent (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂))
  fontaineMazurCaseOneAssembly_holds DworkFamily.G.fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_of_big_monodromy_Fq (residualMatchAnyImage_of_hilbert_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT
    dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable fqn s0
end DworkFamily.X
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.X
open DworkFamily.F DworkFamily.Q
include hGA1 hCoh hCRe in
open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.X.fontaineMazurRegularCaseTwo_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.X.FontaineMazurRegularCaseTwo :=
  have h := hCoh
  have O : TotallyRealFunctoriality.Open := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (BundledImplications.K.LL.LocalLanglandsResults.op hGA1.toA2)) h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1.toA2)
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (BundledImplications.K.lifting_hypotheses_bundle_of hGA1.toA2)) h
  have dT : AutomorphyTowerDescentRegular := automorphyTowerDescentRegular_of_DeT0_of_Up ((BundledImplications.D.P1.secondTowerDescentImplication hGA1.p1 hCRe) s) lifting_auxiliary_third_holds
  have dC : DescCW := descCW dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : AutomorphyBiquadraticDescentRegular := automorphyBiquadraticDescentRegular_of_weakBaseChange O.op4.op1.dn ((BundledImplications.D.P1.galoisZeroImplication hGA1.p1) s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWw := primeSwitchRegular_of_lifting ((BundledImplications.D.P1.liftingMonodromy hGA1.p1 hCRe) s) ((BundledImplications.D.P1.automorphyLiftingSplit hGA1.p1 hCRe) s) ((BundledImplications.D.P1.galoisZeroImplication hGA1.p1) s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : InitialReductionRegularCaseTwo := initialReductionRegularCaseTwo_of_inputs DworkFamily.Z.existsSplitPrime_holds omNegS cycTwrS
    (psiExS DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    bigl bigWe_of normMemPowersSquarefree_holds (modulus_choice_congruent (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂))
  fontaineMazurCaseTwoAssembly_holds DworkFamily.G.fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_structure_congruent geometric_detClass_trivial (residualRealisationCongruent_of_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC
    dT dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable fqn rational_rep_detClass_trivial (familyDetClassTrivial_of_fermatDetIsNthPower (fermat_det_isNthPower TotallyRealModularity.chebotarevDegreeOne_holds)) s0
end DworkFamily.X
namespace DworkFamily
include hGA1 hCoh hCRe in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazurRegular_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.FontaineMazurRegularWeights₂ :=
  DworkFamily.X.fontaineMazurRegularOfCases_holds ((BundledImplications.D.BundledDworkFamilyAutomorphy.X.fontaineMazurRegularFirstCase_of_hypothesis hGA1 hCoh hCRe) s) ((BundledImplications.D.BundledDworkFamilyAutomorphy.X.fontaineMazurRegularCaseTwo_of_spec hGA1 hCoh hCRe) s) DworkFamily.Q.fina
end DworkFamily
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.St
include hGA1 hCoh hCRe in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazurRegular_statement_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.St.FontaineMazurRegularWeights := DworkFamily.St.fontaineMazurRegularWeights_of ((BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazurRegular_of_spec hGA1 hCoh hCRe) s)
end DworkFamily.St
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
noncomputable section
namespace DworkFamily.St
include hGA1 hCoh hCRe in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazurConsecutive_statement_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.St.FontaineMazurConsecutiveWeights := DworkFamily.St.fontaineMazurConsecutive_statement_of ((BundledImplications.D.BundledDworkFamilyAutomorphy.Q.fontaineMazurConsecutive_of_spec hGA1 hCoh hCRe) s)
end DworkFamily.St
end
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazurConsecutive_bundled : FontaineMazurPrimeRank₂ := (BundledImplications.D.BundledDworkFamilyAutomorphy.Q.fontaineMazurConsecutive_of_spec hGA1 hCoh hCRe) (FurtherClosedImplications.DworkFamilyAutomorphy.spec_of_twisted_trace_formula htwistedSpectral)
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazurRegular_bundled : FontaineMazurRegularWeights₂ := (BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazurRegular_of_spec hGA1 hCoh hCRe) (FurtherClosedImplications.DworkFamilyAutomorphy.spec_of_twisted_trace_formula htwistedSpectral)
namespace St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazurRegular_statement_bundled : St.FontaineMazurRegularWeights := (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazurRegular_statement_of_spec hGA1 hCoh hCRe) (FurtherClosedImplications.DworkFamilyAutomorphy.spec_of_twisted_trace_formula htwistedSpectral)
end St
namespace St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazurConsecutive_statement_bundled : St.FontaineMazurConsecutiveWeights := (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazurConsecutive_statement_of_spec hGA1 hCoh hCRe) (FurtherClosedImplications.DworkFamilyAutomorphy.spec_of_twisted_trace_formula htwistedSpectral)
end St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazur_compatible_system₂ : X.FontaineMazurSystemOddPrimeRank := (BundledImplications.D.BundledDworkFamilyAutomorphy.X.fontaineMazurCompatibleSystem_of_spec hGA1 hCoh hCRe) (FurtherClosedImplications.DworkFamilyAutomorphy.spec_of_twisted_trace_formula htwistedSpectral)
end DworkFamily
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.FontaineMazurAllRanksInputs
open DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks
include hGA1 hCoh hCRe htwistedSpectral in
open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurAllRanksInputs.stageEIn : PrimeSwitchIrreducible ∧ AutomorphyDescentAllRanks ∧ AutomorphicTowerDescent ∧ AutomorphicCMFieldDescent ∧ QuadraticStepKeepsDisjoint ∧ BigImageTwistStable ∧ DworkParameterChoice :=
  have h := hCoh
  have O : TotallyRealFunctoriality.Open := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (BundledImplications.K.LL.LocalLanglandsResults.op hGA1.toA2)) h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1.toA2)
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (BundledImplications.K.lifting_hypotheses_bundle_of hGA1.toA2)) h
  have dT : AutomorphicTowerDescent := automorphicTowerDescent_of_DeT0_of_Up (BundledImplications.D.P1.towerDescentMain hGA1.p1 hCRe htwistedSpectral) lifting_auxiliary_third_holds
  have dC : AutomorphyDescentAllRanks := brauer_descent_anyRank dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : AutomorphicCMFieldDescent := automorphicCMFieldDescent_of_weakBaseChange O.op4.op1.dn (BundledImplications.D.P1.galoisZeroMain hGA1.p1 hCRe htwistedSpectral) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have seed : SeedX := DworkFamily.AutomorphicInductionAllRanks.seedX_of X.S.sp X.S.desc AutomorphyLifting.E.at' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have sw : PrimeSwitchIrreducible := primeSwitchIrreducible_of_onCyclotomic (primeSwitchIrreducibleOnCyclotomic_of_clifford DworkFamily.ResidualMatchingAllRanks.cliffordCentralExtension_holds (BundledImplications.D.P1.secondLiftMain hGA1.p1 hCRe htwistedSpectral) ((BundledImplications.D.P1.automorphyLiftingSplitEveryRank hGA1.p1 hCRe) ((BundledImplications.D.P1.liftingInputsEveryRank hGA1.p1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral))) (BundledImplications.D.P1.galoisZeroMain hGA1.p1 hCRe htwistedSpectral)
    seed (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) AutomorphyLifting.E.at' PolarisedDeformation.K.ch PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p))
  have s0 : DworkParameterChoice := step0x DworkFamily.Z.existsSplitPrime_holds splitCyclotomicTower_holds (twistingCharacterExists_of_cmCharacterExistence DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM
    TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain bigl bigWeX (DworkFamily.DeterminantClassAllRanks.modulus_choice_any_rank (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) residualTwistRationalModel_holds
  ⟨sw, dC, dT, dF, quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain, big_image_twist_stable, s0⟩
end DworkFamily.FontaineMazurAllRanksInputs
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily
open DworkFamily.F
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazur_odd_of_doublePoint (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) : FontaineMazurOddRankAtLeastThree :=
  have ⟨sw, dC, dT, dF, q, tw, s0⟩ := (BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurAllRanksInputs.stageEIn hGA1 hCoh hCRe htwistedSpectral)
  DworkFamily.FontaineMazurAllRanks.fontaineMazur_odd_of_familyUnipotentOdd (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero hq hqu) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_odd_of_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT dF q tw s0
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazur_all_of_doublePoint_disc (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) (disc : DiscHyp) : FontaineMazurRankAtLeastThree :=
  have ⟨sw, dC, dT, dF, q, tw, s0⟩ := (BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurAllRanksInputs.stageEIn hGA1 hCoh hCRe htwistedSpectral)
  DworkFamily.FontaineMazurAllRanks.fontaineMazur_all_of_familyUnipotentOdd (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero hq hqu) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_of_chebotarev_disc (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank disc) sw dC dT dF q tw s0
end DworkFamily
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase.PrimeSwitchFiniteInertia
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.X DworkFamily.FontaineMazurAllRanks DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction DworkFamily.ClearedFamilyPolarisation DworkFamily.FiniteOrderTwist
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {D₀ : Set (Ideal Zb)} {e m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ} {μ : HodgeTateWeightFamily p}
end DworkFamily.FontaineMazurCoprimeCase.PrimeSwitchFiniteInertia
namespace DworkFamily.FontaineMazurCoprimeCase
open DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks
include hGA1 hCoh hCRe htwistedSpectral in
open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledPrimeSwitching.primeSwitchIrreducible_smallPrime : PrimeSwitchSmallPrime :=
  have h := hCoh
  have K : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (BundledImplications.K.lifting_hypotheses_bundle_of hGA1.toA2)) h
  have seed : SeedX := DworkFamily.AutomorphicInductionAllRanks.seedX_of K.S.sp K.S.desc AutomorphyLifting.E.at' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  PrimeSwitchFiniteInertia.swS DworkFamily.ResidualMatchingAllRanks.cliffordCentralExtension_holds (BundledImplications.D.P1.liftMain₂ hGA1.p1 hCRe htwistedSpectral) ((BundledImplications.D.P1.automorphyLiftingSplitEveryRank hGA1.p1 hCRe) ((BundledImplications.D.P1.liftingInputsEveryRank hGA1.p1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral))) (BundledImplications.D.P1.galoisZeroMain hGA1.p1 hCRe htwistedSpectral) seed (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille K.R.flirr)
    AutomorphyLifting.E.at' PolarisedDeformation.K.ch PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
end DworkFamily.FontaineMazurCoprimeCase
end
end

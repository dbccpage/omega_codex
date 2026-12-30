import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part11
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part16
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.Q
include hGA1 hCoh hCRe in
open DworkFamily.F AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.Q.fontaineMazur_incongruent_case (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.Q.FontaineMazurIncongruentCase :=
  have h := hCoh
  have O : TotallyRealFunctoriality.Open := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)) h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.lifting_hypotheses_bundle_of hGA1)) h
  have dT : DescTC := descTC ((FurtherClosedImplications.LF.tower_descent hGA1 hCRe) s)
  have dC : GaloisAutomorphicDescent := galoisAutomorphicDescent_holds dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : BiquadraticCMDescent := biquadraticCMDescent_of_inputs O.op4.op1.dn ((FurtherClosedImplications.LF.gal0 hGA1) s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWc := automorphy_prime_switch_of_lifting ((FurtherClosedImplications.LF.lifting_statement_holds hGA1 hCRe) s) ((FurtherClosedImplications.LF.automorphy_lifting_split hGA1 hCRe) s) ((FurtherClosedImplications.LF.gal0 hGA1) s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : InitialDataIncongruent := step0c1 DworkFamily.Z.existsSplitPrime_holds omNegS cycTwrS
    (psiExS DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    bigl bigWe_of normMemPowersSquarefree_holds (modulus_choice_incongruent (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂))
  fontaine_mazur_reduction_assembly DworkFamily.G.fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_of_big_monodromy_Fq (residualMatchAnyImage_of_hilbert_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT
    dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable fqn s0
end DworkFamily.Q
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.Q
include hGA1 hCoh hCRe in
open DworkFamily.F AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.Q.fontaineMazurConsecutive_caseTwo_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.Q.FontaineMazurCongruentCase :=
  have h := hCoh
  have O : TotallyRealFunctoriality.Open := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)) h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.lifting_hypotheses_bundle_of hGA1)) h
  have dT : DescTC := descTC ((FurtherClosedImplications.LF.tower_descent hGA1 hCRe) s)
  have dC : GaloisAutomorphicDescent := galoisAutomorphicDescent_holds dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : BiquadraticCMDescent := biquadraticCMDescent_of_inputs O.op4.op1.dn ((FurtherClosedImplications.LF.gal0 hGA1) s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWc := automorphy_prime_switch_of_lifting ((FurtherClosedImplications.LF.lifting_statement_holds hGA1 hCRe) s) ((FurtherClosedImplications.LF.automorphy_lifting_split hGA1 hCRe) s) ((FurtherClosedImplications.LF.gal0 hGA1) s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : InitialDataCongruent := step0c2 DworkFamily.Z.existsSplitPrime_holds omNegS cycTwrS
    (psiExS DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    bigl bigWe_of normMemPowersSquarefree_holds (modulus_choice_congruent (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂))
  fontaineMazur_congruent_reduction DworkFamily.G.fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_structure_congruent geometric_detClass_trivial (residualRealisationCongruent_of_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT
    dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable fqn rational_rep_detClass_trivial (familyDetClassTrivial_of_fermatDetIsNthPower (fermat_det_isNthPower TotallyRealModularity.chebotarevDegreeOne_holds)) s0
include hGA1 hCoh hCRe in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.Q.fontaineMazurConsecutive_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.FontaineMazurPrimeRank₂ :=
  fontaineMazur_of_two_cases ((FurtherClosedImplications.DworkFamilyAutomorphy.Q.fontaineMazur_incongruent_case hGA1 hCoh hCRe) s) ((FurtherClosedImplications.DworkFamilyAutomorphy.Q.fontaineMazurConsecutive_caseTwo_of_spec hGA1 hCoh hCRe) s) fina
end DworkFamily.Q
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.X
open DworkFamily.F
include hGA1 hCoh hCRe in
open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.X.fontaineMazurOddResidueDegree_of_spec_of_lifting (s : UnitaryTraceFormula.TwistedSpectralExpansion) (liftM : AutomorphyLifting.X.LiftM) : DworkFamily.X.FontaineMazurOddResidueDegree :=
  have h := hCoh
  have O : TotallyRealFunctoriality.Open := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)) h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.lifting_hypotheses_bundle_of hGA1)) h
  have dT : AutomorphyTowerDescentRegular := automorphyTowerDescentRegular_of_DeT0_of_Up ((FurtherClosedImplications.LF.tower_descent hGA1 hCRe) s) lifting_auxiliary_third_holds
  have dC : DescCW := descCW dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : AutomorphyBiquadraticDescentRegular := automorphyBiquadraticDescentRegular_of_weakBaseChange O.op4.op1.dn ((FurtherClosedImplications.LF.gal0 hGA1) s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWw := primeSwitchRegular_of_lifting liftM ((FurtherClosedImplications.LF.automorphy_lifting_split hGA1 hCRe) s) ((FurtherClosedImplications.LF.gal0 hGA1) s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : InitialReductionRegular := step0w2 DworkFamily.Z.existsSplitPrime_holds DworkFamily.Z.omNeg DworkFamily.Z.cycTwr
    (DworkFamily.Z.psiEx_of DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    (exists_primes_with_order_divisible (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) bigl (DworkFamily.T.inducedRepIrreducibleAdequate_of_adequacy PolarisedDeformation.H.adequate₂)
  fontaineMazurOddResidueAssembly_holds DworkFamily.G.fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_of_big_monodromy_Fq (residualMatchAnyImage_of_hilbert_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw
    dC dT dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable s0
include hGA1 hCoh hCRe in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.X.fontaineMazurCompatibleSystem_of_spec_of_lifting (s : UnitaryTraceFormula.TwistedSpectralExpansion) (liftM : AutomorphyLifting.X.LiftM) : DworkFamily.X.FontaineMazurSystemOddPrimeRank :=
  DworkFamily.X.fontaineMazurCompatibleSystem_of_oddResidueDegree ((FurtherClosedImplications.DworkFamilyAutomorphy.X.fontaineMazurOddResidueDegree_of_spec_of_lifting hGA1 hCoh hCRe) s liftM)
include hGA1 hCoh hCRe in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.X.fontaineMazurCompatibleSystem_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.X.FontaineMazurSystemOddPrimeRank := (FurtherClosedImplications.DworkFamilyAutomorphy.X.fontaineMazurCompatibleSystem_of_spec_of_lifting hGA1 hCoh hCRe) s ((FurtherClosedImplications.LF.X.lifting_monodromy hGA1 hCRe) s)
end DworkFamily.X
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.X
open DworkFamily.F DworkFamily.Q
include hGA1 hCoh hCRe in
open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.X.fontaineMazurRegularFirstCase_of_hypothesis (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.X.FontaineMazurRegularFirstCase :=
  have h := hCoh
  have O : TotallyRealFunctoriality.Open := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)) h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.lifting_hypotheses_bundle_of hGA1)) h
  have dT : AutomorphyTowerDescentRegular := automorphyTowerDescentRegular_of_DeT0_of_Up ((FurtherClosedImplications.LF.tower_descent hGA1 hCRe) s) lifting_auxiliary_third_holds
  have dC : DescCW := descCW dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : AutomorphyBiquadraticDescentRegular := automorphyBiquadraticDescentRegular_of_weakBaseChange O.op4.op1.dn ((FurtherClosedImplications.LF.gal0 hGA1) s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWw := primeSwitchRegular_of_lifting ((FurtherClosedImplications.LF.X.lifting_monodromy hGA1 hCRe) s) ((FurtherClosedImplications.LF.automorphy_lifting_split hGA1 hCRe) s) ((FurtherClosedImplications.LF.gal0 hGA1) s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : InitialReductionRegularCaseOne := initialReductionRegularCaseOne_of_inputs DworkFamily.Z.existsSplitPrime_holds omNegS cycTwrS
    (psiExS DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    bigl bigWe_of normMemPowersSquarefree_holds (modulus_choice_incongruent (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂))
  fontaineMazurCaseOneAssembly_holds DworkFamily.G.fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_of_big_monodromy_Fq (residualMatchAnyImage_of_hilbert_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT
    dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable fqn s0
end DworkFamily.X
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.X
open DworkFamily.F DworkFamily.Q
include hGA1 hCoh hCRe in
open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.X.fontaineMazurRegularCaseTwo_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.X.FontaineMazurRegularCaseTwo :=
  have h := hCoh
  have O : TotallyRealFunctoriality.Open := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)) h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.lifting_hypotheses_bundle_of hGA1)) h
  have dT : AutomorphyTowerDescentRegular := automorphyTowerDescentRegular_of_DeT0_of_Up ((FurtherClosedImplications.LF.tower_descent hGA1 hCRe) s) lifting_auxiliary_third_holds
  have dC : DescCW := descCW dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : AutomorphyBiquadraticDescentRegular := automorphyBiquadraticDescentRegular_of_weakBaseChange O.op4.op1.dn ((FurtherClosedImplications.LF.gal0 hGA1) s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWw := primeSwitchRegular_of_lifting ((FurtherClosedImplications.LF.X.lifting_monodromy hGA1 hCRe) s) ((FurtherClosedImplications.LF.automorphy_lifting_split hGA1 hCRe) s) ((FurtherClosedImplications.LF.gal0 hGA1) s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : InitialReductionRegularCaseTwo := initialReductionRegularCaseTwo_of_inputs DworkFamily.Z.existsSplitPrime_holds omNegS cycTwrS
    (psiExS DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    bigl bigWe_of normMemPowersSquarefree_holds (modulus_choice_congruent (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂))
  fontaineMazurCaseTwoAssembly_holds DworkFamily.G.fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_structure_congruent geometric_detClass_trivial (residualRealisationCongruent_of_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC
    dT dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable fqn rational_rep_detClass_trivial (familyDetClassTrivial_of_fermatDetIsNthPower (fermat_det_isNthPower TotallyRealModularity.chebotarevDegreeOne_holds)) s0
end DworkFamily.X
namespace DworkFamily
include hGA1 hCoh hCRe in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazurRegular_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.FontaineMazurRegularWeights₂ :=
  DworkFamily.X.fontaineMazurRegularOfCases_holds ((FurtherClosedImplications.DworkFamilyAutomorphy.X.fontaineMazurRegularFirstCase_of_hypothesis hGA1 hCoh hCRe) s) ((FurtherClosedImplications.DworkFamilyAutomorphy.X.fontaineMazurRegularCaseTwo_of_spec hGA1 hCoh hCRe) s) DworkFamily.Q.fina
end DworkFamily
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.St
include hGA1 hCoh hCRe in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazurRegular_statement_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.St.FontaineMazurRegularWeights := DworkFamily.St.fontaineMazurRegularWeights_of ((FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazurRegular_of_spec hGA1 hCoh hCRe) s)
end DworkFamily.St
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
noncomputable section
namespace DworkFamily.St
include hGA1 hCoh hCRe in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazurConsecutive_statement_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.St.FontaineMazurConsecutiveWeights := DworkFamily.St.fontaineMazurConsecutive_statement_of ((FurtherClosedImplications.DworkFamilyAutomorphy.Q.fontaineMazurConsecutive_of_spec hGA1 hCoh hCRe) s)
end DworkFamily.St
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily
include htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.spec_of_twisted_trace_formula : UnitaryTraceFormula.TwistedSpectralExpansion := UnitaryTraceFormula.spec_of htwistedSpectral
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazurConsecutive_holds : FontaineMazurPrimeRank₂ := (FurtherClosedImplications.DworkFamilyAutomorphy.Q.fontaineMazurConsecutive_of_spec hGA1 hCoh hCRe) (FurtherClosedImplications.DworkFamilyAutomorphy.spec_of_twisted_trace_formula htwistedSpectral)
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazurRegular_holds : FontaineMazurRegularWeights₂ := (FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazurRegular_of_spec hGA1 hCoh hCRe) (FurtherClosedImplications.DworkFamilyAutomorphy.spec_of_twisted_trace_formula htwistedSpectral)
namespace St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazurRegular_statement_holds : St.FontaineMazurRegularWeights := (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazurRegular_statement_of_spec hGA1 hCoh hCRe) (FurtherClosedImplications.DworkFamilyAutomorphy.spec_of_twisted_trace_formula htwistedSpectral)
end St
namespace St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazurConsecutive_statement_holds : St.FontaineMazurConsecutiveWeights := (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazurConsecutive_statement_of_spec hGA1 hCoh hCRe) (FurtherClosedImplications.DworkFamilyAutomorphy.spec_of_twisted_trace_formula htwistedSpectral)
end St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_compatible_system₂ : X.FontaineMazurSystemOddPrimeRank := (FurtherClosedImplications.DworkFamilyAutomorphy.X.fontaineMazurCompatibleSystem_of_spec hGA1 hCoh hCRe) (FurtherClosedImplications.DworkFamilyAutomorphy.spec_of_twisted_trace_formula htwistedSpectral)
end DworkFamily
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt Hecke incl)
open AutomorphicTensorProduct (sat satI und fd)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.PolarisableRepresentation
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct BaseChangeAndInduction.TwistActionPoleCount RamifiedTwistIsobaric ConjugateSelfDualLift
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
section
variable {k : Fld} [NumberField k] {N : ℕ}
end
section
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyReal k] [IsCMField k'] {N : ℕ}
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.BaseChangeLifting.exists_baseChange_satake_pow {s σ η} (C : CycExt k k' 2 s σ η) (hN : 0 < N) {P : Cusp k (Fin N)} (un : P.Unitary)
    (hv : ∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) :
    ∃ P' : Cusp k' (Fin N), P'.Unitary ∧ AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P' hN} ∧ (∀ φ, P'.inf φ = P.inf (φ.comp (incl C.le))) ∧
      ∀ w, (P.loc (und C.le w)).Sph → (P'.loc w).Sph ∧ sat (P'.loc w) = (sat (P.loc (und C.le w))).map (· ^ fd C.le w) := by
  obtain ⟨v, hs, x, hx, hne⟩ := hv
  have I : AutomorphicTensorProduct.In := (ClosedImplications.AutomorphicImplications.Top.inn hGA1)
  have O : TotallyRealFunctoriality.Open := (ClosedImplications.AutomorphicImplications.T.op hGA1)
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inl inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} uA
  have hip := (((I.p1 k k' 2 s σ η C Nat.prime_two {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [multiplicityPairing_orb (tw_ne I.glob hN hs (localCharacter_ne_unramified hx hne)) η (Multiset.map_singleton _ _)] at hip
  obtain ⟨a, rfl⟩ := exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (rank_sing a).symm.trans
    ((((I.wops k k' C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} := W
  refine ⟨τ, un', W', inf_lift (ClosedImplications.AutomorphicImplications.T.reRes hGA1) C.le hN un un' W', fun w sw => ?_⟩
  have X := ((O.op4.op3.X2' k k' C.le (Or.inl inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sw)
  refine ⟨B.1 _ (Multiset.mem_singleton_self _), ?_⟩
  simpa [AutomorphicTensorProduct.satI] using B.2
end
end UnitaryTraceFormula.PolarisableRepresentation
end
end

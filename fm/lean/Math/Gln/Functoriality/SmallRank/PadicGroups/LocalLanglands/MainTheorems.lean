import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.NonsplitInduction
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.Assembly.CMFields.Main
import Gln.Functoriality.SmallRank.Assembly.TensorProducts.ExactTypes
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalFunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.Main
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.Main
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.Main
section
namespace LocalLanglandsCorrespondence
theorem M.bt (I : GlobalFamilyInputs) : CyclicBaseChangeOnSupports := bcT (end1_holds I) I.gl galA M.is M.ol (M.pg I.gl) (M.sg I) (M.tg I) M.mr M.ri M.rf M.rs M.rt
  (M.et I) PolarisedDeformation.flMain
theorem M.bx (I : GlobalFamilyInputs) : BcX := bcX (end1_holds I) I.gl.glob (M.bt I) M.rt exP (M.up I)
theorem tensorBaseChangeOfGlobalInputs_holds : TensorBaseChangeOfGlobalInputs := fun I t => ⟨M.t3' I t, M.et I, M.bt I⟩
theorem cyc (C : AutomorphicTensorProduct.Core) (f : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (g : PolarisedDeformation.GaloisRepresentationAtSplitPlace) : CyclicBaseChangeOnSupports ∧ BcX := ⟨M.bt (inp C f g), M.bx (inp C f g)⟩
end LocalLanglandsCorrespondence
end
section
namespace LocalLanglandsCorrespondence.LocalLanglandsMain
open AutomorphicTensorProduct.TensorProductFromCohomology
variable (h : UnitarySimilitudeShimura.HasCoh)
include h
theorem inp : LocalLanglandsCorrespondence.GlobalFamilyInputs := LocalLanglandsCorrespondence.inp (core_of_hasCoh h) BaseChangeAndInduction.Main.archimedeanBaseChange_holds (galois_representation_property_of h)
theorem supercuspidalCorrespondenceExists_holds₂ : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.end1_holds (inp h)
theorem tt2 : CMBaseChange.ParahoricTensorTransfer := CMBaseChange.parahoricTensorTransfer_holds (lifting_hypotheses_bundle_of h) (lifting_hypotheses_bundle_of h).core (lifting_initial_case_of h) weakProductFinitePlacesNonunitary_statement_holds EN_supportCharsFromGamma isobaric_patching_holds
theorem nonvanishing_statement_holds : UnitaryWhittaker.NonVanS := UnitaryWhittaker.nonVanS_all unitary_lift_holds (tensorProduct_hypotheses_of h) fieldConstructions_holds₂
theorem bt2 : CMBaseChange.BaseChangeForTwistsUniform := PolarisedDeformation.baseChangeForTwistsUniform_of_out ((lifting_hypotheses_bundle_of h).bOut clozel_unitary_holds (inp h).h90 isobaric_patching_holds)
theorem e2 : TensorProductLocalParameters.E2 := ⟨supercuspidalCorrespondenceExists_holds₂ h, CMBaseChange.t4F (core_of_hasCoh h) (tt2 h), ArchimedeanWhittakerTheory.t4i (core_of_hasCoh h) (nonvanishing_statement_holds h), CMBaseChange.ramanujan_almost_all_rank_le_five (core_of_hasCoh h)⟩
theorem c16 : TotallyRealFunctoriality.WeakInductionBaseChangeOverBase ∧ TotallyRealFunctoriality.CMExtensionIsobaricStatement ∧ TensorProductLocalParameters.CMInductionBaseChangeExist ∧ CMBaseChange.C5w ∧ TotallyRealFunctoriality.C5k := CMBaseChange.cm_induction_and_baseChange (inp h) (bt2 h) ArchimedeanWhittakerTheory.cm_exact_gamma_product ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds
theorem op : TotallyRealFunctoriality.Open := ⟨core_of_hasCoh h, galois_representation_property_of h, tt2 h, bt2 h, nonvanishing_statement_holds h, ArchimedeanWhittakerTheory.mbX, UnitaryWhittaker.A.archB2⟩
theorem tensor : TensorProductLocalParameters.T2 ∧ TotallyRealFunctoriality.SatakeTensorOverCMFields := TotallyRealFunctoriality.tensor (op h)
theorem thmC : TotallyRealAndCMFunctoriality.FunctorialityTheorems := TotallyRealFunctoriality.theoremC (op h)
end LocalLanglandsCorrespondence.LocalLanglandsMain
end
section
namespace LocalLanglandsCorrespondence.Top
theorem coh : UnitarySimilitudeShimura.HasCoh := AutomorphicTensorProduct.hasCoh AutomorphicTensorProduct.etCoh
theorem localLanglands_supercuspidal : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.LocalLanglandsMain.supercuspidalCorrespondenceExists_holds₂ coh
theorem e2 : TensorProductLocalParameters.E2 := LocalLanglandsCorrespondence.LocalLanglandsMain.e2 coh
theorem tensor : TensorProductLocalParameters.T2 ∧ TotallyRealFunctoriality.SatakeTensorOverCMFields := LocalLanglandsCorrespondence.LocalLanglandsMain.tensor coh
theorem theoremC : TotallyRealAndCMFunctoriality.FunctorialityTheorems := LocalLanglandsCorrespondence.LocalLanglandsMain.thmC coh
end LocalLanglandsCorrespondence.Top
end

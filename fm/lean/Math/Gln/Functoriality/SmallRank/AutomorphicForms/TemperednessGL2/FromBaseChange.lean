import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.Defs
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.WhittakerFamilies
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.RankFive
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.UnipotentTypes
import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SignCharacter
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
namespace GT.H
open AutomorphicTensorProduct.TensorProductFromCohomology
theorem c3_of (T : AsmTop) (B : QuadraticBaseChangeGL2Exists) (C : AutomorphicTensorProduct.Core) (t : CMBaseChange.ParahoricTensorTransfer) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (M : TotallyRealFunctoriality.MbX) (i : TensorProductLocalParameters.T4i) : C3two :=
  T C.gl S TotallyRealFunctoriality.v4 B (TotallyRealFunctoriality.smf C.gl) (TotallyRealFunctoriality.inf4 C.gl M) (CMBaseChange.t4F C t) i RankinSelbergTheory.Main.ms (CMBaseChange.ramanujan_almost_all_rank_le_five C)
theorem mbX (c : ArchimedeanWhittakerTheory.SectionCoefficientVector) : TotallyRealFunctoriality.MbX := ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general (ArchimedeanWhittakerTheory.mbX' (ArchimedeanWhittakerTheory.entireWhittakerFamily_of_sectionCoefficientVector c) ArchimedeanWhittakerTheory.gx)
theorem c3_coh (T : AsmTop) (B : QuadraticBaseChangeGL2Exists) (c : ArchimedeanWhittakerTheory.SectionCoefficientVector) (h : UnitarySimilitudeShimura.HasCoh) : C3two :=
  c3_of T B (core_of_hasCoh h) (CMBaseChange.parahoricTensorTransfer_holds (lifting_hypotheses_bundle_of h) (lifting_hypotheses_bundle_of h).core (lifting_initial_case_of h) weakProductFinitePlacesNonunitary_statement_holds EN_supportCharsFromGamma isobaric_patching_holds)
    (LocalLanglandsCorrespondence.supercuspidalCorrespondence_of_galois (core_of_hasCoh h) BaseChangeAndInduction.Main.archimedeanBaseChange_holds (galois_representation_property_of h)) (mbX c)
    (ArchimedeanWhittakerTheory.tempered_at_infinity_of_nonvanishing (core_of_hasCoh h) (ArchimedeanWhittakerTheory.mb' (ArchimedeanWhittakerTheory.entireWhittakerFamily_of_sectionCoefficientVector c) ArchimedeanWhittakerTheory.gx) (UnitaryWhittaker.nonVanS_all unitary_lift_holds (tensorProduct_hypotheses_of h) fieldConstructions_holds₂))
end GT.H

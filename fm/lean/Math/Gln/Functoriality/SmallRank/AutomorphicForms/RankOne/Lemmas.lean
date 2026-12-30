import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.GaloisModel
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Main
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.TwoBlockParabolic
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MaximalParabolic
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.LocalConverseTheorem
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Main
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.Main
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Correspondence
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
namespace LocalCoefficients
open AutomorphicRepresentationsGL
theorem oth : PadicHodgeAndWeilGroupHypotheses :=
  ⟨PadicHodge.local_admissibility_laws, PadicHodge.weilDeligneProperties_holds, fun p _ => PadicHodge.localPotDiagonalizable_of_EG p (BreuilKisin.eg p), BreuilKisin.kisin_potentially_crystalline_lifting_rings, ClassFieldsTheory.classFieldTheory_of_reciprocity, ClassFieldsTheory.chebotarev_holds₂, ClassFieldsTheory.deligne41,
    ClassFieldsTheory.deligne511, WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂, WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity⟩
theorem wlf : WeilGroupTheorems := oth.weilGroupTheorems_of_hypotheses
theorem inv : T.Inv := AutomorphicRepresentationsGL.inv
theorem cusps : T.Cusps := AutomorphicRepresentationsGL.cusps
theorem habs : T.HeckeAbs := AutomorphicRepresentationsGL.heckeAbs
theorem conj : T.Conj := AutomorphicRepresentationsGL.conj
theorem gl1 : T.GL1CuspFormsAreHeckeCharacters := AutomorphicRepresentationsGL.gl1
theorem cc : T.CentralCharacterExistsUnique := AutomorphicRepresentationsGL.cc
theorem locF_holds : T.LocalComponentsAdmissible := LocalHarmonicAnalysis.locAll.1
theorem locInf : T.LocInf := LocalHarmonicAnalysis.locAll.2.1
theorem complexConjLocalComponents_holds : T.ComplexConjLocalComponents := LocalHarmonicAnalysis.locAll.2.2.1
theorem locConj : T.LocConj := LocalHarmonicAnalysis.locAll.2.2.2
theorem ht' (S : SupercuspidalCorrespondenceExists) : LocalLanglandsExistsPerField := localLanglands_of_supercuspidal wlf S LocalHarmonicAnalysis.badulescu_renard_langlands_classification LocalHarmonicAnalysis.z91 LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂
theorem ht (S : SupercuspidalCorrespondenceExists) : LocalLanglandsGL :=
  localLanglandsGL_of_existsPerField wlf ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.deligne41 (ht' S) (LocalHarmonicAnalysis.henniartLocalConverseTheorem_of_gamma_multiplicativity LocalHarmonicAnalysis.j31) LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds LocalHarmonicAnalysis.j27 LocalHarmonicAnalysis.j31 LocalHarmonicAnalysis.j82 LocalHarmonicAnalysis.j94 (LocalHarmonicAnalysis.z98 wlf (ht' S))
theorem recs (S : SupercuspidalCorrespondenceExists) : IsRecs rec' := Classical.epsilon_spec (ht S)
end LocalCoefficients

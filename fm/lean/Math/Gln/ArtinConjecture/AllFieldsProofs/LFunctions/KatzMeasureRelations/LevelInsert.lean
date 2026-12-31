import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.LevelInsertStatement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Avatar
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace ArtinAllFieldsLemmas.LevelInsertPrime
open ArtinSoluble ArtinSoluble.Z

theorem levelOf_eq (K : IntermediateField ℚ Qb) [NumberField K] (S : Set QPlace) :
    ArtinAllFieldsProofs.Z.G.levelOf K S = ArtinSoluble.C.Zeta.pl K '' S := by
  ext w
  simp only [ArtinAllFieldsProofs.Z.G.levelOf, Set.mem_ofPred_eq, Set.mem_image]
  exact exists_congr fun v => and_congr_right fun _ =>
    ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h, fun h => congrArg HeightOneSpectrum.asIdeal h⟩

end ArtinAllFieldsLemmas.LevelInsertPrime

open ArtinSoluble ArtinSoluble.Z in
theorem ArtinAllFieldsProofs.Z.G.headLevelInsert_holds : ArtinAllFieldsProofs.Z.G.HeadLevelInsert := by
  intro K _ S hS v hv
  refine ⟨ArtinSoluble.C.Zeta.pl K v, rfl, ?_, ?_⟩
  · rw [ArtinAllFieldsLemmas.LevelInsertPrime.levelOf_eq]
    exact fun h => hv ((ArtinSoluble.C.Zeta.FunctionalEquation₂.mem_image (F := K) hS).1 h)
  · rw [ArtinAllFieldsLemmas.LevelInsertPrime.levelOf_eq, ArtinAllFieldsLemmas.LevelInsertPrime.levelOf_eq]
    exact ArtinSoluble.C.Zeta.FunctionalEquation₂.image_add (F := K)

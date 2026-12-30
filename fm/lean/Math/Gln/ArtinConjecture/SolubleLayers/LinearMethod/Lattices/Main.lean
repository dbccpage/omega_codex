import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Lattices.LevelLowering
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Lattices.Embedding
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ChangeOfWeight.Main
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.PositiveLevel
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModels.Main
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModels.FiniteModel
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.NebentypusRelation
open ArtinGalois.Fam Filter
namespace ArtinSoluble.L.Lat

set_option maxHeartbeats 800000 in
theorem PinMatch_holds : PinMatch := by
  intro h1 h2 h4 B D c W0 C sp χ f0 δ hE ev le I hI fin W ε εA cc U Uw d pin pos
  obtain ⟨π, un, fib⟩ := fibre C h1 h2 h4 sp δ ev le hI
  refine ⟨π, un, fun m R _ _ φ h => ?_⟩
  have : Finite R := .of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective (I m) (fun a => (h.2.2 a).2) h.2.1)
  obtain ⟨a, ha⟩ := fib m
  obtain ⟨b, hb⟩ := eventually_atTop.1 (X.ChangeOfWeight₂.weight hE un pin ev δ hI d (fin m) h)
  obtain ⟨k, ak, bk, ck⟩ : ∃ k, a ≤ k ∧ b ≤ k ∧ cc ≤ k := ⟨a + b + cc, by omega⟩
  obtain ⟨T, V, ok, M⟩ := ha k ak R φ h
  obtain ⟨T', V', ok'⟩ := ops d un φ ck
  exact lower C d un φ pos ck ⟨T', V', ok', hb k bk T V T' V' ok.1 ok.2 ok'.1 ok'.2 _ _ M⟩

theorem twistedCohomologyEmbedding_holds : ArtinGalois.Fam.TwistedCohomologyEmbedding := twistedCohomologyEmbedding_of nebentypusDataPinnedPositiveLevel_holds PinMatch_holds (finiteCochainModelOfParts_holds naturalFiniteCochainModel_holds heckeOpsExistOverPadicClosure_holds)
end ArtinSoluble.L.Lat

import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.ConjugateDualExistence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.Main
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.ConjDualFormConditional.conjDualExistsOfParameters_holds : ArtinGalois.AutomorphicHeckeAnalysis.ConjDualFormConditional.ConjDualExistsOfParameters := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ConjDualFormConditional.ConjDualExistsOfParameters ArtinGalois.AutomorphicHeckeAnalysis.ConjDualFormExistence.ConjDualFormExists
  intro hT hone hnp hpe hip haw k _ _ π
  obtain ⟨g, -, -, -, hg⟩ := ArtinGaloisProofs.a12_b41.starEx ArtinGaloisProofs.a12_b41.galConj
    (ArtinGaloisProofs.a12_b41.cDual ArtinGaloisProofs.a12_b41.dualRootsConjugateOfSmall_holds) hT hT.compTw hone hnp hpe hip haw k π.out
  exact ⟨g, hg⟩

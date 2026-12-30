import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.Reduction
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalStatements.BaseChangePart02
set_option autoImplicit false

theorem ArtinGalois.ConditionalReductions.induction_local_global_reduction_holds : ArtinGalois.ConditionalReductions.InductionLemmaOfWeilDeligne := fun hWDa hWDe hDeg hFl hC hR =>
  ArtinGaloisProofs.e_e51.induction_local_global_of_local_facts hWDa hWDe hDeg hFl hC hR

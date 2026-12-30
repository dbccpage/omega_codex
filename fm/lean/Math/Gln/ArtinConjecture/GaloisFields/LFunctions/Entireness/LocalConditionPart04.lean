import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.DistinctConstituents
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
set_option autoImplicit false
open ArtinGalois.Par
noncomputable section

theorem ArtinGalois.FamilyConductorBounds.entLocD_holds : ArtinGalois.FamilyConductorBounds.EntLocD := by
  unfold ArtinGalois.FamilyConductorBounds.EntLocD
  intro _ _ _ _ _ _ _ _ k k' L K _ _ _ _ hS T Tw _ _ a ε r _ Bv _ _ _
  exact ⟨0, fun e _ t _ SK m c η SKp _ _ _ _ Φ _ _ i => ArtinGaloisProofs.LocalParameterResInd.ex_dual (η i)⟩

import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.AlexanderWhitney.InductiveStep
set_option autoImplicit false

theorem ArtinGalois.StokesWedgeAlexanderWhitney.alexanderWhitneyConvexOfStokes_holds : ArtinGalois.StokesWedgeAlexanderWhitney.AlexanderWhitneyConvexOfStokes := by
  unfold ArtinGalois.StokesWedgeAlexanderWhitney.AlexanderWhitneyConvexOfStokes ArtinGalois.StokesWedgeAlexanderWhitney.AlexanderWhitneyConvex
  intro hS hW hR q q'
  have hP : ArtinGaloisProofs.AlexanderWhitneyInduction.P q' q := by
    induction q with
    | zero => exact ArtinGaloisProofs.AlexanderWhitneyInduction.base q'
    | succ r ih => exact ArtinGaloisProofs.AlexanderWhitneyInduction.step hS hW hR q' r ih
  refine ⟨(-1) ^ (q' * q), ?_⟩
  intro E V W F _ _ _ _ _ _ _ _ _ _ _ _ B s ho hc
  obtain ⟨T, h1, h2, h3, -, h5⟩ := hP E V W F B s ho hc
  refine ⟨T, h1, h2, fun h => h3 (by omega), ?_⟩
  intro β η hβ hη y hy
  rw [h5 β η hβ hη y hy]
  push_cast
  rfl

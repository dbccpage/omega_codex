import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.AssemblyStatements
set_option autoImplicit false
noncomputable section
open ArtinAllFieldsProofs.P3_11 ArithmeticGroupCohomology

theorem ArtinAllFieldsProofs.P3_11.cutPolResG_holds : ArtinAllFieldsProofs.P3_11.CutPolResG := by
  unfold ArtinAllFieldsProofs.P3_11.CutPolResG
  intro hHS hN T Q M 𝒬 ℳ κ δ _ _ _ _ _ _ _ _ _ _ ι ι' π σ p K W ad u U W' a a' t n hpar hW' ha hmod x
  have h := hHS T Q π.ker (AutomorphicCohomology.coefficientModule a (AutomorphicCohomology.matRep W) ι) n (fun _ => t) (fun i hi y => by
    obtain ⟨δ', i1, i2, W'', z, hm, hk⟩ := hmod i (n - i) (by omega)
    exact hN T Q M 𝒬 ℳ κ δ δ' ι ι' π σ p K W ad u U W' W'' z a a' t i (n - i) hpar hW' ha hm hk y) x
  rw [Finset.prod_const, Finset.card_range] at h
  exact h

import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.HarmonicProjection
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section

set_option maxHeartbeats 800000 in
theorem ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.eigenclassIsHarmonicReduction_holds : ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.EigenclassIsHarmonicReduction := by
  unfold ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.EigenclassIsHarmonicReduction
  intro hN hC hX
  unfold ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.EigenclassIsHarmonic
  intro hIn Q _ Uw S A M i cl hr hcl hhr x hx
  obtain ⟨c, hc, hcx, cE⟩ := hC hN hIn Q Uw S A M i cl hcl x hx
  obtain ⟨y, yI, yD, yE, ey⟩ := ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.HarmonicEigenclass.step hIn M i cl hr hcl hhr (hN hIn Q Uw S A M) c hc cE
  exact ⟨y, hX hIn Q Uw S A M i y yI yD yE, ey.trans hcx⟩

import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.NonEisensteinEigenclasses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.HarmonicRepresentative
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section

set_option maxHeartbeats 800000 in
theorem ArtinGalois.HarmonicCochainModel.eigenclassHarmonicOfParts_holds : ArtinGalois.HarmonicCochainModel.EigenclassHarmonicOfParts := by
  unfold ArtinGalois.HarmonicCochainModel.EigenclassHarmonicOfParts
  intro hN hC hX
  unfold ArtinGalois.HarmonicCochainModel.EigenclassIsHarmonic₂
  intro hIn B D Uw S A M i cl hr hcl hhr x hx
  obtain ⟨c, hc, hcx, cE⟩ := hC hN hIn D Uw S A M i cl hcl x hx
  obtain ⟨y, yI, yD, yE, ey⟩ := ArtinGaloisProofs.HarmonicEigenclass.step hIn M i cl hr hcl hhr (hN hIn D Uw S A M) c hc cE
  exact ⟨y, hX hIn D Uw S A M i y yI yD yE, ey.trans hcx⟩

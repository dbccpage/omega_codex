import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.BoundednessOfSums
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter
open scoped Classical
noncomputable section

open ArtinGaloisProofs.stepBd2 in
theorem ArtinGalois.StepBoundSupport.stepBdJ_holds : ArtinGalois.StepBoundSupport.StepBdJ := by
  unfold ArtinGalois.StepBoundSupport.StepBdJ ArtinGalois.StepBoundSupport.StepBdF
  intro ha hb hc a ε r hL F K _ _ h
  let _ := ArtinGalois.alg h
  intro hTC hG hP A A' φ X hA hA' hae hφ hX w
  obtain ⟨s, σ, η, C⟩ := ArtinGaloisProofs.SphericalBaseChange.cyc h hG hP
  have hu : AutomorphicTensorProduct.und C.le w = w.under (𝓞 F) := by rw [AutomorphicTensorProduct.placeBelow_eq_iff₃]; rfl
  rw [bdd_ofSum ha hc hL A hA φ hφ, bdd_ofSum ha hc hL A' hA' X hX, ← hu]
  exact hb F K _ s σ η C hP hTC w (isoE A) (isoE A') (unit_isoE A) (unit_isoE A') (weakBaseChange_isobaricSum C.le A A' hA hA' hae)

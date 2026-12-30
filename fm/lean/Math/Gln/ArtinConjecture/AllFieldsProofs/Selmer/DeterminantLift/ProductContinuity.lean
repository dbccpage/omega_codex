import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantCharacterLift
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
theorem cont_mul {A T : Type} [CommRing A] [TopologicalSpace T] (h₁ h₂ : T → A) (H₁ : IsCont A h₁) (H₂ : IsCont A h₂) :
    IsCont A fun t => h₁ t * h₂ t := by
  obtain ⟨N₁, hN₁, hm₁, hc₁⟩ := H₁
  obtain ⟨N₂, hN₂, hm₂, hc₂⟩ := H₂
  refine ⟨N₁ * N₂, hN₁.mul hN₂, fun t => Submodule.mul_mem_mul (hm₁ t) (hm₂ t), fun n t => ?_⟩
  filter_upwards [hc₁ n t, hc₂ n t] with t' h1 h2
  have e : h₁ t' * h₂ t' - h₁ t * h₂ t = h₁ t' * (h₂ t' - h₂ t) + (h₁ t' - h₁ t) * h₂ t := by ring
  rw [e]
  change _ ∈ (Ring.jacobson A ^ n : Ideal A) • ((N₁ * N₂ : Submodule A A) : Ideal A)
  change _ ∈ (Ring.jacobson A ^ n : Ideal A) • (N₂ : Ideal A) at h2
  change _ ∈ (Ring.jacobson A ^ n : Ideal A) • (N₁ : Ideal A) at h1
  rw [Ideal.smul_eq_mul] at h1 h2 ⊢
  refine Ideal.add_mem _ ?_ ?_
  · have := Ideal.mul_mem_mul (hm₁ t') h2
    rwa [mul_left_comm] at this
  · have := Ideal.mul_mem_mul h1 (hm₂ t)
    rwa [mul_assoc] at this

end ArtinAllFieldsProofs.DeterminantCharacterLift

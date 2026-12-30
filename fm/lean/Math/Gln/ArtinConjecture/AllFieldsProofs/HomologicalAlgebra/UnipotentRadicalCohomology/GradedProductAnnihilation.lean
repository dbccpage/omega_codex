import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.AssemblyStatements
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open ArithmeticGroupCohomology

theorem productAnnihilationReduction_holds : ProductAnnihilationReduction := by
  unfold ProductAnnihilationReduction
  intro hHS hL hR T T' 𝒢 𝒢' Γ Γ' δ δ' _ _ _ _ _ _ _ _ _ _ _ _ K K' ι ι' W₁ W₂ W₁₂ b a a' n f hW hf x
  have key : ∀ i ≤ n, ∀ y : groupCohomology (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep (MonoidHom.fst Γ Γ').ker
      (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι')) i) (n - i), f (n - i) • y = 0 := by
    intro i hi
    rcases hf (n - i) (Nat.sub_le n i) with ⟨t, ht, hk⟩ | ⟨t, ht, hk⟩
    · exact hL T T' 𝒢 𝒢' Γ Γ' δ δ' K K' ι ι' W₁ W₂ W₁₂ b a (n - i) i (f (n - i)) t hW ht hk
    · rw [Nat.sub_sub_self hi] at hk
      exact hR T T' 𝒢 𝒢' Γ Γ' δ δ' K K' ι ι' W₁ W₂ W₁₂ b a' (n - i) i (f (n - i)) t hW ht hk
  have h := hHS T' (Γ × Γ') (MonoidHom.fst Γ Γ').ker
    (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι')) n (fun i => f (n - i)) key x
  have e : (∏ i ∈ Finset.range (n + 1), f (n - i)) = ∏ p ∈ Finset.range (n + 1), f p := by
    simpa using Finset.prod_range_reflect f (n + 1)
  rw [← e]
  exact h

end ArtinAllFieldsProofs.P3_11

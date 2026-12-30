import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BorelEquivariantFunctional

namespace GeneralLinearForms.Proofs₂.PeelingInduction
open GeneralLinearForms.ArchimedeanModels

theorem main : WhittakerMellinEntireContinuation → St_pole → LeadingFunctionalOfPole → LeadingFunctionalVanishing → LeadingFunctionalTorusEquivariance → LeadingFunctionalUnipotentInvariance → LeadingFunctionalFunctionalEquation → BorelEquivariantFunctionalRankOne → St_peel := by
  intro mH pole lst pkK pkT pkU pkF pk0 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' kL kR hμ hS
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact pk0 𝕜 μ X R 𝒱 𝔑 ℓ z p p' kL kR hμ hS
  · obtain ⟨σ₀, H, hH⟩ := mH 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR hμ.1 hl hS
    obtain ⟨s₁, hs⟩ := pole 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR σ₀ H hμ hl hS hH
    obtain ⟨i₀, s₀, ℓ', hL⟩ := lst 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' σ₀ H s₁ hH hs
    have T := pkT 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR σ₀ H i₀ s₀ ℓ' hμ.1 hS hH hL
    have U := pkU 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR σ₀ H i₀ s₀ ℓ' hμ.1 hl hS hH hL T.2.1
    have F := pkF 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR σ₀ H i₀ s₀ ℓ' hμ hl hS hH hL
    have K := pkK 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' σ₀ H i₀ s₀ ℓ' hH hL
    exact ⟨_, ℓ', ⟨T.1, T.2.1, U, T.2.2.1, T.2.2.2⟩, F, fun v hv h => K v hv fun t => h _⟩

end GeneralLinearForms.Proofs₂.PeelingInduction

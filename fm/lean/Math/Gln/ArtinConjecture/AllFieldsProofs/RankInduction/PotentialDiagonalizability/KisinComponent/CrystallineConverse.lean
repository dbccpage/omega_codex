import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.LocalSteps
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.EmbeddingConjugation.HodgeTateNumbers
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem crys_inv (𝒦' : PField p) (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) (hR : Realises 𝒦' k P j)
    (ρ : PadicHodge.LRep p n) (σ σ' : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) (h : LocalLiftingRing.HodgeTateWeightFamily p) (Mw : PadicHodge.Γ p → Multiset ℤ)
    (hC : Carries j 𝒦'.fixingSubgroup ρ σ) (hρ : ∀ γ, PadicHodge.HasHT 𝒦'.fixingSubgroup ρ γ (Mw γ))
    (hσ : PadicHodge.D.S k k P h σ) (hσ' : PadicHodge.D.S k k P h σ') :
    PadicHodge.Crys 𝒦'.fixingSubgroup (PadicHodge.localPullbackRep j σ') ∧ ∀ γ, PadicHodge.HasHT 𝒦'.fixingSubgroup (PadicHodge.localPullbackRep j σ') γ (Mw γ) := by
  obtain ⟨_, hind, hloc⟩ := hR
  have hj : PadicHodge.Ind j P := hind
  have hH : PadicHodge.localGaloisComap j k P = 𝒦'.fixingSubgroup := hloc
  obtain ⟨hdR', hcr'⟩ := hσ'
  obtain ⟨hdR, hcr⟩ := hσ
  have hdR'' : PadicHodge.deRhamWithHodgeTateWeights n p k P σ' h := hdR'
  have hcr'' : PadicHodge.cris n p k P σ' := hcr'
  have hdR₀ : PadicHodge.deRhamWithHodgeTateWeights n p k P σ h := hdR
  have hcr₀ : PadicHodge.cris n p k P σ := hcr
  refine ⟨?_, fun γ => ?_⟩
  · have c := hcr''.2 j hj
    rwa [hH] at c
  · have e1 := ArtinAllFieldsProofs.EmbeddingConjugation.ht_at hj σ' h hdR'' hcr'' γ
    have e2 := ArtinAllFieldsProofs.EmbeddingConjugation.ht_at hj σ h hdR₀ hcr₀ γ
    rw [hH] at e1 e2
    have hc : ∀ g ∈ 𝒦'.fixingSubgroup, PadicHodge.localPullbackRep j σ g = ρ g := fun g hg => hC g hg
    intro i
    rw [hρ γ i, ← ArtinAllFieldsProofs.EmbeddingConjugation.hodgeTateSpace_congr₅ hc γ i, ← e2 i, e1 i]

end ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection

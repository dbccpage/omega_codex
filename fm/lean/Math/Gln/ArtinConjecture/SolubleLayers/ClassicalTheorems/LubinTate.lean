import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.UniversalCover

namespace ArtinSoluble.ClassicalResults
open P

theorem exists_cover {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) {C : Type} [NormedField C]
    [NormedAlgebra (PadicAlgCl p) C] (B : Boundary p C) {f : ℕ} (hf : 2 ≤ f) {κ : Type} [Field κ] [Fintype κ]
    [CharP κ p] (hκ : Fintype.card κ = p ^ f) (τ₀ : κ →+* B.k) : ∃ L : Cover B f κ, L.τ₀ = τ₀ :=
  have := B.ultraC
  have := B.complete
  Honda.Dat.exists_cover ⟨hf, hκ, τ₀⟩ hp

end ArtinSoluble.ClassicalResults

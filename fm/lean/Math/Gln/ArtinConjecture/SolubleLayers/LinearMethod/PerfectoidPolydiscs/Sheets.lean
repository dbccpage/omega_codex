import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Cochains
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}
variable {Γ : Type} [Group Γ] (ρ : Γ →* S →ₐ[ℂ_[p]] S) (Γ₀ : Subgroup Γ)

structure IsSheet (Z' U : Set (Pt p S)) : Prop where
  isOpen : OpenIn U Z'
  mem_iff : ∀ γ, ∀ x ∈ U, x.comap (ρ γ) ∈ U ↔ γ ∈ Γ₀

structure Descends (𝒞 : Cx (Pt p R) (AlexanderSpanierDeRhamCochain p R)) (𝒟 : Cx (Pt p S) (AlexanderSpanierDeRhamCochain p S)) (f : R →ₐ[ℂ_[p]] S) (Z' U : Set (Pt p S)) (Z : Set (Pt p R))
    (k : ℤ) (ψ : AlexanderSpanierDeRhamCochain p S) (φ : AlexanderSpanierDeRhamCochain p R) : Prop where
  top : 𝒟.Closed Z' k ψ
  top_null : 𝒟.NullOn (Z' \ U) ψ
  base : 𝒞.Closed Z k φ
  base_null : 𝒞.NullOn (Z \ Pt.comap f '' U) φ
  eq : 𝒟.Exact U k (ψ - AlexanderSpanierDeRhamCochain.map f φ)

def Deep (Z : Set (Pt p R)) (m : ℤ) : Prop := ∀ r > 0, ∀ j < m, (small r).Vanishes Z j
end ArtinSoluble.L.BerkovichSpaces

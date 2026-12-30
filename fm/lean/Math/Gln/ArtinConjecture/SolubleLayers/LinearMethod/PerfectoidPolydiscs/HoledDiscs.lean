import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DiscsWithHoles.GeneralBase
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}
open Polynomial
variable {ι : Type} [Fintype ι]

variable {ρ : ℝ} {a : ι → R} {r : ι → ℝ} {k : ℤ}
theorem IsDiscWithHoles.surj (h : IsDiscWithHoles Z ρ a r) {ω : AlexanderSpanierDeRhamCochain p R[X]} (hω : deRhamComplex.Closed (discWithHoles Z ρ a r) k ω) :
    ∃ φ ψ, deRhamComplex.Exact (discWithHoles Z ρ a r) k (ω - holeSum a r φ ψ) ∧ deRhamComplex.Closed Z k φ ∧ ∀ j, deRhamComplex.Closed Z (k - 1) (ψ j) := (Hole.Gal.holds h).surj k ω hω
theorem IsDiscWithHoles.inj (h : IsDiscWithHoles Z ρ a r) {φ : AlexanderSpanierDeRhamCochain p R} {ψ : ι → AlexanderSpanierDeRhamCochain p R} (hφ : deRhamComplex.Closed Z k φ) (hψ : ∀ j, deRhamComplex.Closed Z (k - 1) (ψ j))
    (h0 : deRhamComplex.Exact (discWithHoles Z ρ a r) k (holeSum a r φ ψ)) : deRhamComplex.Exact Z k φ ∧ ∀ j, deRhamComplex.Exact Z (k - 1) (ψ j) := (Hole.Gal.holds h).inj k φ ψ h0 hφ hψ
end ArtinSoluble.L.BerkovichSpaces

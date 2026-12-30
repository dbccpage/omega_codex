import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Cochains
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}
open Polynomial
variable {ι : Type} [Fintype ι]

def discWithHoles (Z : Set (Pt p R)) (ρ : ℝ) (a : ι → R) (r : ι → ℝ) : Set (Pt p R[X]) :=
  {x | x.comap CAlgHom ∈ Z ∧ x X ≤ ρ ∧ ∀ j, r j ≤ x (X - Polynomial.C (a j))}

structure IsDiscWithHoles (Z : Set (Pt p R)) (ρ : ℝ) (a : ι → R) (r : ι → ℝ) : Prop where
  space : IsSpace Z
  pos : 0 < ρ
  rad : ∀ j, r j ∈ Set.Ioc 0 ρ
  mem : ∀ x ∈ Z, ∀ j, x (a j) ≤ ρ
  apart : ∀ x ∈ Z, ∀ i j, i ≠ j → r j ≤ x (a i - a j)

def holeSum (a : ι → R) (r : ι → ℝ) (φ : AlexanderSpanierDeRhamCochain p R) (ψ : ι → AlexanderSpanierDeRhamCochain p R) : AlexanderSpanierDeRhamCochain p R[X] :=
  AlexanderSpanierDeRhamCochain.map CAlgHom φ + ∑ j, AlexanderSpanierDeRhamCochain.map CAlgHom (ψ j) * AlexanderSpanierDeRhamCochain.dlog (r j / 2) (X - Polynomial.C (a j))

structure Hole.Holds (Z : Set (Pt p R)) (ρ : ℝ) (a : ι → R) (r : ι → ℝ) : Prop where
  surj : ∀ k ω, deRhamComplex.Closed (discWithHoles Z ρ a r) k ω →
    ∃ φ ψ, deRhamComplex.Exact (discWithHoles Z ρ a r) k (ω - holeSum a r φ ψ) ∧ deRhamComplex.Closed Z k φ ∧ ∀ j, deRhamComplex.Closed Z (k - 1) (ψ j)
  inj : ∀ k φ ψ, deRhamComplex.Exact (discWithHoles Z ρ a r) k (holeSum a r φ ψ) → deRhamComplex.Closed Z k φ → (∀ j, deRhamComplex.Closed Z (k - 1) (ψ j)) →
    deRhamComplex.Exact Z k φ ∧ ∀ j, deRhamComplex.Exact Z (k - 1) (ψ j)

variable (p) in
def Hole.base (H : Type) [NormedField H] [NormedAlgebra ℂ_[p] H] [IsUltrametricDist H] : Pt p H := .of (.id _ H)

end ArtinSoluble.L.BerkovichSpaces

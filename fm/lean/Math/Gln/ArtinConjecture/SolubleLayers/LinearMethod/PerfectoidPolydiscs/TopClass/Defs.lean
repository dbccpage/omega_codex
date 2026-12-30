import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.KunnethDefs
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {k l : ℤ}

structure ChainIn (Z A : Set (Pt p R)) (k : ℤ) (φ : AlexanderSpanierDeRhamCochain p R) : Prop where
  deg : φ ∈ deRhamComplex.deg k
  reg : ∀ x ∈ Z, φ ∈ deRhamComplex.reg x
  null : ∀ x ∈ Z, x ∉ A → φ ∈ deRhamComplex.null x

structure ExactIn (Z A : Set (Pt p R)) (k : ℤ) (φ : AlexanderSpanierDeRhamCochain p R) : Prop where
  deg : φ ∈ deRhamComplex.deg k
  prim : ∃ b, ChainIn Z A (k - 1) b ∧ deRhamComplex.NullOn Z (φ - AlexanderSpanierDeRhamCochain.D b)

structure IsLine (f : R →ₐ[ℂ_[p]] S) (t : S) (Z' : Set (Pt p S)) (Z : Set (Pt p R)) (I : Set ℝ) : Prop where
  base : IsSpace Z
  pos : ∀ r ∈ I, 0 < r
  lower : ∀ r ∈ I, Ioo 0 r ⊆ I
  lt : ∀ y ∈ Z', ∃ r ∈ I, y t < r
  proper : ∀ r ∈ I, IsProper f (Z' ∩ {y | y t ≤ r}) Z
  disc : ∀ r ∈ I, ∀ k ω, deRhamComplex.Closed (Z' ∩ {y | y t ≤ r}) k ω → ∃ φ, deRhamComplex.Closed Z k φ ∧ deRhamComplex.Exact (Z' ∩ {y | y t ≤ r}) k (ω - AlexanderSpanierDeRhamCochain.map f φ)
  surj : ∀ r ∈ I, ∀ k ω, deRhamComplex.Closed (Z' ∩ {y | y t = r}) k ω → ∃ φ ψ, deRhamComplex.Closed Z k φ ∧ deRhamComplex.Closed Z (k - 1) ψ ∧
    deRhamComplex.Exact (Z' ∩ {y | y t = r}) k (ω - (AlexanderSpanierDeRhamCochain.map f φ + AlexanderSpanierDeRhamCochain.map f ψ * AlexanderSpanierDeRhamCochain.dlog (r / 2) t))
  inj : ∀ r ∈ I, ∀ k φ ψ, deRhamComplex.Closed Z k φ → deRhamComplex.Closed Z (k - 1) ψ →
    deRhamComplex.Exact (Z' ∩ {y | y t = r}) k (AlexanderSpanierDeRhamCochain.map f φ + AlexanderSpanierDeRhamCochain.map f ψ * AlexanderSpanierDeRhamCochain.dlog (r / 2) t) → deRhamComplex.Exact Z k φ ∧ deRhamComplex.Exact Z (k - 1) ψ

def Top.level (f : R →ₐ[ℂ_[p]] S) (t : AddChar (PInvertedNaturals p) S) (n : ℕ) : Polynomial R →ₐ[ℂ_[p]] S := Polynomial.aevalTower f (t (ppow p (-n)))

def AlexanderSpanierDeRhamCochain.topOf {ι X : Type} [Fintype ι] (D : Disc p ι X) : AlexanderSpanierDeRhamCochain p (Hol D) := AlexanderSpanierDeRhamCochain.prod fun i => AlexanderSpanierDeRhamCochain.top (1 / 2) (Hol.coord D i 1)
end ArtinSoluble.L.BerkovichSpaces

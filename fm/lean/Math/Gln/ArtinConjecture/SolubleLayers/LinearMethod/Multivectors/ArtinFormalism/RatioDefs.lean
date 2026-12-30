import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.MultivectorDefs
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Chars
open Blk (H twist IsSec Off Frame)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G : Type} [CommGroup G] [TopologicalSpace G]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)]

variable (K A) in
abbrev AllPos : Type := ∀ v (δ : (K v)ˣ →ₜ* Aˣ), Fin (half (K v)) → H δ

def AllPos.at (x : AllPos A K) (δ : Blocks N A K) : Position δ := fun a => x a.1 _ a.2.2

def IsZariskiOpen₂ (Z : Set (Chars G C)) : Prop :=
  ∀ U, Affinoid U → ∀ χ ∈ Z ∩ U, ∃ g : Chars G C → C, Approx U g ∧ g χ ≠ 0 ∧ ∀ ψ ∈ U, g ψ ≠ 0 → ψ ∈ Z

structure HolMulti {δ : Chars G C → Blocks N A K} (Z : Set (Chars G C)) (z : ∀ χ, Multi (δ χ)) : Prop where
  isZariskiOpen₃ : IsZariskiOpen₂ Z
  off : ∀ χ ∈ Z, ∀ v i, Off (δ χ v i)
  hol : ∀ U, Affinoid U → ∀ χ ∈ Z ∩ U, ∀ s : ∀ ψ, Position (δ ψ), (∀ a, IsSec (monomials G C) U (s · a)) →
    ∃ (g : Chars G C → C) (f : Chars G C → A), Approx U g ∧ Approx U f ∧ g χ ≠ 0 ∧ ∀ ψ ∈ U, g ψ ≠ 0 → g ψ • z ψ (s ψ) = f ψ

variable (E : Edge p G) (loc : ∀ v, (K v)ˣ →ₜ* G)

structure EdgeOf : Prop where
  isLocal : ∀ v, Blk.IsLocal E (loc v)
  D_eq : E.D = .closure {g | ∃ (v : V) (u : (K v)ˣ), ‖(u : K v)‖ = 1 ∧ loc v u = g}

def IsMult (f Θ : Chars G C → A) : Prop :=
  ∃ (k : ℕ) (g : ℕ → G), (∀ n, g n ∈ ⨆ v, (loc v).toMonoidHom.range) ∧ ∀ ζ : Roots p C, E.Far fun n δ => ∀ χ, χ = E.θ ζ n * δ →
    (∀ v, High k (χ.comp (loc v))) → ∃ c : A, ∀ ψ : Chars G C, (∀ d ∈ E.D, ψ d = 1) → f (χ * ψ) = (ψ (g n) : C) • c * Θ (χ * ψ)

def Cross (Θ Θ' : Chars G C → A) : Prop :=
  ∀ᶠ χ in E.near C, ∀ ψ : Chars G C, (∀ d ∈ E.D, ψ d = 1) → Θ' χ * Θ (χ * ψ) = Θ χ * Θ' (χ * ψ)

end ArtinSoluble.L.Multivectors

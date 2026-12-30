import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.MultivectorDefs
noncomputable section
namespace ArtinSoluble.L.Multivectors.MultivectorExtension
open Filter Topology Chars
open Blk (H twist IsSec Off Frame)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G V : Type} [CommGroup G] [TopologicalSpace G] {K : V → PField p}

def units (loc : ∀ v, (K v)ˣ →ₜ* G) : Set G := {g | ∃ (v : V) (u : (K v)ˣ), ‖(u : K v)‖ = 1 ∧ loc v u = g}

def HolIn [NormedField C] [NormedAddCommGroup A] [NormedSpace C A] (Y : Set (Chars G C)) (f : Chars G C → A) : Prop :=
  ∀ X, Affinoid X → X ⊆ Y → Approx X f

variable [∀ v, FiniteDimensional ℚ_[p] (K v)]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]

def HasChart (β : Blocks N A K) (loc : ∀ v, (K v)ˣ →ₜ* G) (z : Chars G C → ∀ δ : Blocks N A K, Multi δ) (Y : Set (Chars G C))
    (χ₀ : Chars G C) : Prop :=
  ∃ (g : Chars G C → C) (S : ∀ v i, Set (∀ ψ : Chars (K v)ˣ C, H (twist (β v i) (.id _) ψ))), HolIn Y g ∧ g χ₀ ≠ 0 ∧
    (∀ v i, ∀ s ∈ S v i, IsSec (monomials (K v)ˣ C) ((·.comp (loc v)) '' Y) s) ∧
    (∀ v i, Submodule.span A ((· (χ₀.comp (loc v))) '' S v i) = ⊤) ∧
    ∀ s : ∀ (a : Slot N K) (ψ : Chars (K a.1)ˣ C), H (twist (β a.1 a.2.1) (.id _) ψ), (∀ a, s a ∈ S a.1 a.2.1) →
      ∃ (f : Chars G C → A) (M : ℝ), HolIn Y f ∧ ∀ χ ∈ Y, ‖f χ‖ ≤ M ∧
        ((∀ v, Good (blk β loc χ v)) → g χ ≠ 0 → f χ = g χ • z χ (blk β loc χ) fun a => s a (χ.comp (loc a.1)))

end ArtinSoluble.L.Multivectors.MultivectorExtension

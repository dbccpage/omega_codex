import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryPositions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.HolomorphicFunctions
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {X C A G : Type} [NormedField C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  (M : Submonoid (X → C)) (U : Set X) (δ : X → Kˣ →ₜ* Aˣ)

structure IsFam : Prop where
  bdd : UnifLim.Bdd M U
  hol : ∀ u, UnifLim M U fun x => (δ x u : A)
  equi : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝 1, ∀ x ∈ U, ‖(δ x u : A) - 1‖ ≤ ε

structure IsGen : Prop extends IsFam M U δ where
  inv : ∀ j : ℤ, ∃ g : X → A, UnifLim M U g ∧ ∀ x ∈ U, g x * (δ x primeUnit₂ - algebraMap (PadicAlgCl p) A ((p : PadicAlgCl p) ^ j)) = 1

variable {δ} in
def IsSec (s : ∀ x, H (δ x)) : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : NormedAlgebra (PadicAlgCl p) R) (_ : NormOneClass R) (_ : IsUltrametricDist R)
    (_ : CompleteSpace R) (e : X → R →+* A) (B : ℝ) (η : Kˣ →ₜ* Rˣ) (c : H η), UnifLim.Bdd M U ∧ (∀ r, UnifLim M U (e · r)) ∧
    ∀ x ∈ U, IsLin p (e x) ∧ (∀ r, ‖e x r‖ ≤ B * ‖r‖) ∧ ∃ h : Spec (e x) η (δ x), h.map c = s x

variable [CommGroup G] [TopologicalSpace G]

def twist (η : Kˣ →ₜ* Aˣ) (φ : Kˣ →ₜ* G) (χ : Chars G C) : Kˣ →ₜ* Aˣ := η * push (algebraMap C A) (continuous_algebraMap C A) (χ.comp φ)

omit [FiniteDimensional ℚ_[p] K] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] in
@[simp] theorem twist_apply (η : Kˣ →ₜ* Aˣ) (φ : Kˣ →ₜ* G) (χ : Chars G C) (u) : (twist η φ χ u : A) = η u * algebraMap C A (χ (φ u)) := rfl

end ArtinSoluble.L.Blk

import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HolomorphicSections
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {X C A κ G : Type} {K : κ → PField p} [∀ a, FiniteDimensional ℚ_[p] (K a)] [NormedField C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  (M : Submonoid (X → C)) (U : Set X)

def IsForm {K : PField p} {δ : X → Kˣ →ₜ* Aˣ} (L : ∀ x, Module.Dual A (H (δ x))) : Prop :=
  ∀ s : ∀ x, H (δ x), IsSec M U s → UnifLim M U fun x => L x (s x)

inductive IsPoly (δ : ∀ a, X → (K a)ˣ →ₜ* Aˣ) : (∀ x, (∀ a, H (δ a x)) → A) → Prop
  | const {g : X → A} : UnifLim M U g → IsPoly δ fun x _ => g x
  | form (a) {L : ∀ x, Module.Dual A (H (δ a x))} : IsForm M U L → IsPoly δ fun x v => L x (v a)
  | add {P Q} : IsPoly δ P → IsPoly δ Q → IsPoly δ fun x v => P x v + Q x v
  | mul {P Q} : IsPoly δ P → IsPoly δ Q → IsPoly δ fun x v => P x v * Q x v

variable [CommGroup G] [TopologicalSpace G]

def PolyOn (δ : ∀ a, Chars G C → (K a)ˣ →ₜ* Aˣ) (Z : Set (Chars G C)) (P : ∀ χ, (∀ a, H (δ a χ)) → A) : Prop :=
  ∀ U, Chars.Affinoid U → ∀ χ ∈ Z ∩ U, ∃ (g : Chars G C → C) (Q : _), Chars.Approx U g ∧ g χ ≠ 0 ∧
    IsPoly (Chars.monomials G C) U δ Q ∧ ∀ ψ ∈ U, g ψ ≠ 0 → ψ ∈ Z ∧ ∀ v, g ψ • P ψ v = Q ψ v

def Full (φ : ∀ a, (K a)ˣ →ₜ* G) : Prop :=
  ∀ l : ∀ a, (K a)ˣ →ₜ* Multiplicative ℚ_[p], ∃ L : G →ₜ* Multiplicative ℚ_[p], ∀ a u, L (φ a u) = l a u

end ArtinSoluble.L.Blk

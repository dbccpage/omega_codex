import Gln.ArtinConjecture.GaloisFields.Topology.EquivariantCells.MajorantComparison

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TSpace
open Classical ArtinGalois.HermitianSpaceCohomology

section Tri2
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {B : Base K p} {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
  {𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
  {C Cell : Type} [Group C] [MulAction C Cell]

structure IsTri2 (X : EquivariantCellComplex C Cell) (F : Sys X R M) (rep : Cell → Fr B n) (vx : Cell → List (RealMajorant B n)) : Prop where
  tri : IsTri A ρ X F rep vx
  distinct : ∀ σ τ (k k' : ℕ) (γ γ' : U B.X A) (u u' : 𝒰), actF γ u (rep τ) = rep σ → actF γ' u' (rep τ) = rep σ →
    (vx τ).map (majorantAction₂ γ) = (vx σ).eraseIdx k → (vx τ).map (majorantAction₂ γ') = (vx σ).eraseIdx k' → k = k'
  locfin : ∀ a x, Valid A a → x ∈ cone → ∃ N ∈ nhds x,
    {q : Cell × U B.X A × 𝒰 | actF q.2.1 q.2.2 (rep q.1) = a ∧
      (convexHull ℝ {y | y ∈ (vx q.1).map (majorantAction₂ q.2.1)} ∩ N).Nonempty}.Finite

end Tri2

def TriCompareA : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
    (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (F : Sys X R M) (rep : Cell → Fr B n)
    (vx : Cell → List (RealMajorant B n)), Positive B.X A → IsLevel B n 𝒰 → IsTri2 A ρ X F rep vx → ∀ i : ℕ,
    (∀ G ∈ CocycleSubmodule₂ A ρ i, CellCocycle F i (θ (F := F) rep vx i G)) ∧
    (∀ G ∈ CocycleSubmodule₂ A ρ i, G ∈ BB A ρ i → CellCob F i (θ (F := F) rep vx i G))

def TriCompareB : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
    (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (F : Sys X R M) (rep : Cell → Fr B n)
    (vx : Cell → List (RealMajorant B n)), Positive B.X A → IsLevel B n 𝒰 → IsTri2 A ρ X F rep vx → ∀ i : ℕ,
    (∀ G ∈ CocycleSubmodule₂ A ρ i, CellCob F i (θ (F := F) rep vx i G) → G ∈ BB A ρ i) ∧
    ∀ f : Fn F, CellCocycle F i f → ∃ G ∈ CocycleSubmodule₂ A ρ i, CellCob F i (f - θ (F := F) rep vx i G)

def TriExists2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M),
    Positive B.X A → IsLevel B n 𝒰 →
    ∃ (Cell : Type) (_ : MulAction Unit Cell) (X : EquivariantCellComplex Unit Cell) (F : Sys X R M) (rep : Cell → Fr B n)
      (vx : Cell → List (RealMajorant B n)), IsTri2 A ρ X F rep vx

end ArtinGalois.TSpace

import Gln.ArtinConjecture.GaloisFields.Topology.EquivariantCells.StraightTriangulations

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TSpace
open Classical ArtinGalois.HermitianSpaceCohomology

section Tri3
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {B : Base K p} {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
  {𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
  {C Cell : Type} [Group C] [MulAction C Cell]

structure IsTri3 (X : EquivariantCellComplex C Cell) (F : Sys X R M) (rep : Cell → Fr B n) (vx : Cell → List (RealMajorant B n)) : Prop where
  tri : IsTri A ρ X F rep vx
  distinct : ∀ σ τ (k k' : ℕ), k < (vx σ).length → k' < (vx σ).length → ∀ (γ γ' : U B.X A) (u u' : 𝒰),
    actF γ u (rep τ) = rep σ → actF γ' u' (rep τ) = rep σ →
    (vx τ).map (majorantAction₂ γ) = (vx σ).eraseIdx k → (vx τ).map (majorantAction₂ γ') = (vx σ).eraseIdx k' → k = k'
  locfin : ∀ a x, Valid A a → x ∈ cone → ∃ N ∈ nhds x,
    {q : Cell × U B.X A × 𝒰 | actF q.2.1 q.2.2 (rep q.1) = a ∧
      (convexHull ℝ {y | y ∈ (vx q.1).map (majorantAction₂ q.2.1)} ∩ N).Nonempty}.Finite

end Tri3

def TriCompareA3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
    (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (F : Sys X R M) (rep : Cell → Fr B n)
    (vx : Cell → List (RealMajorant B n)), p.Prime → 3 ≤ p → Positive B.X A → IsLevel B n 𝒰 → IsTri3 A ρ X F rep vx → ∀ i : ℕ,
    (∀ G ∈ CocycleSubmodule₂ A ρ i, CellCocycle F i (θ (F := F) rep vx i G)) ∧
    (∀ G ∈ CocycleSubmodule₂ A ρ i, G ∈ BB A ρ i → CellCob F i (θ (F := F) rep vx i G))

def TriCompareB3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
    (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (F : Sys X R M) (rep : Cell → Fr B n)
    (vx : Cell → List (RealMajorant B n)), p.Prime → 3 ≤ p → Positive B.X A → IsLevel B n 𝒰 → IsTri3 A ρ X F rep vx → ∀ i : ℕ,
    (∀ G ∈ CocycleSubmodule₂ A ρ i, CellCob F i (θ (F := F) rep vx i G) → G ∈ BB A ρ i) ∧
    ∀ f : Fn F, CellCocycle F i f → ∃ G ∈ CocycleSubmodule₂ A ρ i, CellCob F i (f - θ (F := F) rep vx i G)

def TriExists3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M),
    p.Prime → 3 ≤ p → Positive B.X A → IsLevel B n 𝒰 →
    ∃ (Cell : Type) (_ : MulAction Unit Cell) (X : EquivariantCellComplex Unit Cell) (F : Sys X R M) (rep : Cell → Fr B n)
      (vx : Cell → List (RealMajorant B n)), IsTri3 A ρ X F rep vx

def UpToB3 : Prop := UpAcyclic → TriCompareB3

end ArtinGalois.TSpace

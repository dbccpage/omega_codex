import Gln.ArtinConjecture.GaloisFields.Topology.EquivariantCells.Statements
import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalClass.CohomologyShortVectors

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TSpace
open Classical ArtinGalois.HermitianSpaceCohomology

section Tri
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {B : Base K p} {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
  {𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
  {C Cell : Type} [Group C] [MulAction C Cell]

def InOpen (l : List (RealMajorant B n)) (x : RealMajorant B n) : Prop :=
  ∃ w : Fin l.length → ℝ, (∀ k, 0 < w k) ∧ ∑ k, w k = 1 ∧ x = ∑ k, w k • l.get k

structure IsTri (X : EquivariantCellComplex C Cell) (F : Sys X R M) (rep : Cell → Fr B n) (vx : Cell → List (RealMajorant B n)) : Prop where
  triv : ∀ (g : C) (σ : Cell), g • σ = σ
  stalk : ∀ σ, F.stalk σ = ⊤
  len : ∀ σ, (vx σ).length = X.dim σ + 1
  valid : ∀ σ, Valid A (rep σ) ∧ ∀ x ∈ vx σ, x ∈ cone
  indep : ∀ σ, AffineIndependent ℝ (vx σ).get
  face : ∀ σ τ, X.inc σ τ ≠ 0 → ∃ k : ℕ, ∃ γ ∈ U B.X A, ∃ u : 𝒰, actF γ u (rep τ) = rep σ ∧
    (vx τ).map (majorantAction₂ γ) = (vx σ).eraseIdx k ∧ X.inc σ τ = (-1) ^ k ∧ F.res σ τ = ρ u
  all : ∀ σ k, 1 ≤ X.dim σ → k ≤ X.dim σ → ∃ τ, X.inc σ τ ≠ 0 ∧ ∃ γ ∈ U B.X A, ∃ u : 𝒰,
    actF γ u (rep τ) = rep σ ∧ (vx τ).map (majorantAction₂ γ) = (vx σ).eraseIdx k
  cover : ∀ a x, Valid A a → x ∈ cone → ∃! σ, ∃ γ ∈ U B.X A, ∃ u : 𝒰, actF γ u (rep σ) = a ∧ InOpen ((vx σ).map (majorantAction₂ γ)) x
  free : ∀ σ (γ γ' : U B.X A) (u u' : 𝒰) x, actF γ u (rep σ) = actF γ' u' (rep σ) →
    InOpen ((vx σ).map (majorantAction₂ γ)) x → InOpen ((vx σ).map (majorantAction₂ γ')) x → γ = γ' ∧ u = u'

def θ {X : EquivariantCellComplex C Cell} {F : Sys X R M} (rep : Cell → Fr B n) (vx : Cell → List (RealMajorant B n)) (i : ℕ) (G : DegreeComponent B n M i) :
    Fn F := fun σ => if X.dim σ = i then G (rep σ) fun k => (vx σ).getD k.val 0 else 0

def CellCocycle {X : EquivariantCellComplex C Cell} (F : Sys X R M) (i : ℕ) (f : Fn F) : Prop :=
  (∀ σ, f σ ≠ 0 → X.dim σ = i) ∧ cob F f = 0

def CellCob {X : EquivariantCellComplex C Cell} (F : Sys X R M) : ℕ → Fn F → Prop
  | 0, f => f = 0
  | i + 1, f => ∃ b : Fn F, (∀ σ, b σ ≠ 0 → X.dim σ = i) ∧ cob F b = f

end Tri

def TriCompare : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
    (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (F : Sys X R M) (rep : Cell → Fr B n)
    (vx : Cell → List (RealMajorant B n)), Positive B.X A → IsLevel B n 𝒰 → IsTri A ρ X F rep vx → ∀ i : ℕ,
    (∀ G ∈ CocycleSubmodule₂ A ρ i, CellCocycle F i (θ (F := F) rep vx i G)) ∧
    (∀ G ∈ CocycleSubmodule₂ A ρ i, CellCob F i (θ (F := F) rep vx i G) ↔ G ∈ BB A ρ i) ∧
    ∀ f : Fn F, CellCocycle F i f → ∃ G ∈ CocycleSubmodule₂ A ρ i, CellCob F i (f - θ (F := F) rep vx i G)

def TriExists : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M),
    Positive B.X A → IsLevel B n 𝒰 →
    ∃ (Cell : Type) (_ : MulAction Unit Cell) (X : EquivariantCellComplex Unit Cell) (F : Sys X R M) (rep : Cell → Fr B n) (vx : Cell → List (RealMajorant B n)),
      IsTri A ρ X F rep vx

end ArtinGalois.TSpace

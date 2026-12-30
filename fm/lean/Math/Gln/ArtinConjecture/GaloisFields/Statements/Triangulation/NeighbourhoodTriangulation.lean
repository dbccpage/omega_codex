import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.TruncationTriangulation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.NeighbourhoodTriangulation
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation
def orb {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {d : ℕ} (R : Finset (Fin d → X.Z)) :
    Set (Fin d → X.Z) :=
  {σ | ∃ g, ∃ ρ ∈ R, σ = tr X g ρ}

def MeetsT {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (c : ℝ) {d : ℕ} (τ : Fin d → X.Z) : Prop :=
  ∃ t : Fin d → ℝ, (∀ i, 0 ≤ t i) ∧ ∃ i, 0 < t i ∧ ¬ X.Short c (∑ j, t j • (τ j).1, (τ i).2)

def IsNeighbourhoodTriangulation {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι)
    (c c' : ℝ) (R : Finset (Fin (Fintype.card X.ι) → X.Z)) : Prop :=
  (∀ ρ ∈ R, ∀ ρ' ∈ R, ∀ g, tr X g ρ = ρ' → ρ = ρ') ∧
  (∀ ρ ∈ R, (∀ i, (ρ i).1 ∈ X.cone) ∧ ∀ i j, (ρ i).2 = (ρ j).2) ∧
  (∀ ρ ∈ R, X.orient o ρ ≠ 0) ∧
  (∀ ρ ∈ R, Small X ρ) ∧
  (∀ z : X.Z, z.1 ∈ X.cone → (covers X (orb X R) z).Finite) ∧
  (∀ᵐ z ∂X.μ, z.1 ∈ X.cone → ¬ X.Short c' z → (covers X (orb X R) z).ncard = 1) ∧
  (∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (τ : Fin (Fintype.card X.ι - 1) → X.Z), MeetsT X c' τ →
    {σ | σ ∈ orb X R ∧ ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => σ (e ▸ k.succAbove a)) = τ}.Finite ∧
    ∑ᶠ σ ∈ {σ | σ ∈ orb X R ∧ ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => σ (e ▸ k.succAbove a)) = τ},
      X.orient o σ * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
        (if (fun a => σ (e ▸ k.succAbove a)) = τ then ((-1) ^ k.val : ℤ) else 0) = 0) ∧
  (∀ σ ∈ orb X R, ∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (k : Fin (Fintype.card X.ι - 1 + 1)),
    ¬ MeetsT X c' (fun a => σ (e ▸ k.succAbove a)) →
    X.Bdc c (Finset.univ.image fun a => σ (e ▸ k.succAbove a)))

def NeighbourhoodTriangulationExists : Prop := TruncCpt → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι), X.Std → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ →
      ∃ c' : ℝ, 0 < c' ∧ c' ≤ c ∧ ∃ R, IsNeighbourhoodTriangulation X o c c' R
def GeometryOfNeighbourhoodTriang : Prop := NeighbourhoodTriangulationExists → ArtinGalois.SmallTriangulationOrientation.Geo
end ArtinGalois.NeighbourhoodTriangulation

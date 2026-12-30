import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.OrderedFan
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.FineTriangulationFan
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation ArtinGalois.LoewnerFineOrderedFan

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def IsNeighborhoodTriangulation (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (c' : ℝ)
    (R : Finset (Fin (Fintype.card X.ι) → X.Z)) : Prop :=
  (∀ ρ ∈ R, ∀ ρ' ∈ R, ∀ g, tr X g ρ = ρ' → ρ = ρ') ∧
  (∀ ρ ∈ R, (∀ i, (ρ i).1 ∈ X.cone) ∧ ∀ i j, (ρ i).2 = (ρ j).2) ∧
  (∀ ρ ∈ R, X.orient o ρ ≠ 0) ∧
  (∀ z : X.Z, z.1 ∈ X.cone → (covers X (orb X R) z).Finite) ∧
  (∀ᵐ z ∂X.μ, z.1 ∈ X.cone → ¬ X.Short c' z → (covers X (orb X R) z).ncard = 1) ∧
  (∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (τ : Fin (Fintype.card X.ι - 1) → X.Z), MeetsT X c' τ →
    {σ | σ ∈ orb X R ∧ ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => σ (e ▸ k.succAbove a)) = τ}.Finite ∧
    ∑ᶠ σ ∈ {σ | σ ∈ orb X R ∧ ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => σ (e ▸ k.succAbove a)) = τ},
      X.orient o σ * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
        (if (fun a => σ (e ▸ k.succAbove a)) = τ then ((-1) ^ k.val : ℤ) else 0) = 0)

def TriFine : Prop := TruncCpt → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι), X.Std → ∀ c' : ℝ, 0 < c' → ∀ ε : ℝ, 0 < ε →
      ∃ R, IsNeighborhoodTriangulation X o c' R ∧ ∀ σ ∈ orb X R, Fine X ε σ

def FineSmall : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N), X.Std →
    ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, 0 < c → ∀ σ : Fin (Fintype.card X.ι) → X.Z, Fine X ε σ → Small X σ ∧
      ∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (k : Fin (Fintype.card X.ι - 1 + 1)),
        ¬ MeetsT X (c / 2) (fun a => σ (e ▸ k.succAbove a)) →
        X.Bdc c (Finset.univ.image fun a => σ (e ▸ k.succAbove a))

end ArtinGaloisProofs.FineTriangulationFan

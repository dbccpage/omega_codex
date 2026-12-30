import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.NeighbourhoodTriangulation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGalois.LoewnerFineOrderedFan
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
def Near (X : Setup K N) (ε : ℝ) (x y : X.H) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ σ, (hm (y σ) - (((1 - ε) * s : ℝ) : ℂ) • hm (x σ)).PosSemidef ∧
    ((((1 + ε) * s : ℝ) : ℂ) • hm (x σ) - hm (y σ)).PosSemidef

def Fine (X : Setup K N) (ε : ℝ) {d : ℕ} (σ : Fin d → X.Z) : Prop :=
  (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ∀ i j, Near X ε (σ i).1 (σ j).1

def face (X : Setup K N) (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (σ : Fin (Fintype.card X.ι) → X.Z)
    (k : Fin (Fintype.card X.ι - 1 + 1)) : Fin (Fintype.card X.ι - 1) → X.Z :=
  fun a => σ (e ▸ k.succAbove a)

def IsOrderedFanNearRegion (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (c' ε : ℝ) (T : Set (Fin (Fintype.card X.ι) → X.Z)) :
    Prop :=
  (∀ g, ∀ σ ∈ T, tr X g σ ∈ T) ∧
  (∀ σ ∈ T, Fine X ε σ) ∧
  (∀ σ ∈ T, X.orient o σ ≠ 0) ∧
  (∀ z : X.Z, z.1 ∈ X.cone → ¬ X.Short c' z → ∃ σ ∈ T, z.1 ∈ closure (X.openSimplexCone σ) ∧ z.2 = X.tag σ) ∧
  (∀ σ ∈ T, ∀ σ' ∈ T, X.tag σ = X.tag σ' → (X.openSimplexCone σ ∩ X.openSimplexCone σ').Nonempty → σ = σ') ∧
  (∀ z : X.Z, z.1 ∈ X.cone → {σ | σ ∈ T ∧ z.1 ∈ closure (X.openSimplexCone σ) ∧ z.2 = X.tag σ}.Finite) ∧
  (∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1), ∀ σ ∈ T, ∀ k, MeetsT X c' (face X e σ k) →
    ∃ σ' ∈ T, σ' ≠ σ ∧ face X e σ' k = face X e σ k ∧ X.orient o σ' = - X.orient o σ ∧
      ∀ σ'' ∈ T, ∀ k'', face X e σ'' k'' = face X e σ k → (σ'' = σ ∧ k'' = k) ∨ (σ'' = σ' ∧ k'' = k)) ∧
  (∃ F : Finset (Fin (Fintype.card X.ι) → X.Z), (↑F : Set _) ⊆ T ∧
    ∀ σ ∈ T, MeetsT X c' σ → ∃ g, ∃ ρ ∈ F, σ = tr X g ρ)

def OFanEx : Prop := TruncCpt → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι), X.Std → ∀ c' : ℝ, 0 < c' → ∀ ε : ℝ, 0 < ε → ∃ T, IsOrderedFanNearRegion X o c' ε T
def NeighbourhoodTriangulationOfOrderedFan : Prop := OFanEx → ArtinGalois.NeighbourhoodTriangulation.NeighbourhoodTriangulationExists
end ArtinGalois.LoewnerFineOrderedFan

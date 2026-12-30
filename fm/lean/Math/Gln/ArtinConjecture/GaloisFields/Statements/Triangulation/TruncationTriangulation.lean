import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.TriangulationAndUnfolding
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.SmallTriangulationOrientation
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
def Small (X : Setup K N) {d : ℕ} (σ : Fin d → X.Z) : Prop :=
  ∀ i j (v : Fin N → K), X.scaleFreeLength (σ i) v ≤ 2 * X.scaleFreeLength (σ j) v
def tr (X : Setup K N) {d : ℕ} (g : GL (Fin N) K) (σ : Fin d → X.Z) : Fin d → X.Z :=
  fun i => X.vertexAction₂ g (σ i)

def covers (X : Setup K N) (T : Set (Fin (Fintype.card X.ι) → X.Z)) (z : X.Z) :
    Set (Fin (Fintype.card X.ι) → X.Z) :=
  {σ | σ ∈ T ∧ z.1 ∈ X.openSimplexCone σ ∧ z.2 = X.tag σ}

def TriData (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ)
    (T : Set (Fin (Fintype.card X.ι) → X.Z)) (R : Finset (Fin (Fintype.card X.ι) → X.Z)) : Prop :=
  (∀ g, ∀ σ ∈ T, tr X g σ ∈ T) ∧
  ((R : Set (Fin (Fintype.card X.ι) → X.Z)) ⊆ T) ∧
  (∀ σ ∈ T, ∃ g, ∃ ρ ∈ R, σ = tr X g ρ) ∧
  (∀ ρ ∈ R, ∀ ρ' ∈ R, ∀ g, tr X g ρ = ρ' → ρ = ρ') ∧
  (∀ σ ∈ T, (∀ i, (σ i).1 ∈ X.cone) ∧ ∀ i j, (σ i).2 = (σ j).2) ∧
  (∀ σ ∈ T, X.orient o σ ≠ 0) ∧
  (∀ σ ∈ T, Small X σ) ∧
  (∀ σ ∈ T, ∀ g, tr X g σ = σ → g = 1) ∧
  (∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1), ∀ σ ∈ T, ∀ (k : Fin (Fintype.card X.ι - 1 + 1)) g,
    ¬ X.Bdc c (Finset.univ.image fun a => σ (e ▸ k.succAbove a)) →
    tr X g (fun a => σ (e ▸ k.succAbove a)) = (fun a => σ (e ▸ k.succAbove a)) → g = 1) ∧
  (∀ z : X.Z, z.1 ∈ X.cone → (covers X T z).Finite) ∧
  (∀ᵐ z ∂X.μ, z.1 ∈ X.cone → ¬ X.Short c z → (covers X T z).ncard = 1) ∧
  (∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (τ : Fin (Fintype.card X.ι - 1) → X.Z),
    ¬ X.Bdc c (Finset.univ.image τ) →
    {σ | σ ∈ T ∧ ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => σ (e ▸ k.succAbove a)) = τ}.Finite ∧
    ∑ᶠ σ ∈ {σ | σ ∈ T ∧ ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => σ (e ▸ k.succAbove a)) = τ},
      X.orient o σ * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
        (if (fun a => σ (e ▸ k.succAbove a)) = τ then ((-1) ^ k.val : ℤ) else 0) = 0)

def Geo : Prop := TruncCpt → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι), X.Std → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ →
      ∃ T R, TriData X o c T R

def OrientInv : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι) (g : GL (Fin N) K) (σ : Fin (Fintype.card X.ι) → X.Z),
    X.orient o (tr X g σ) = X.orient o σ

def Comb : Prop := OrientInv → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (T : Set (Fin (Fintype.card X.ι) → X.Z))
    (R : Finset (Fin (Fintype.card X.ι) → X.Z)), X.Std → 0 < c → TriData X o c T R →
    ∃ ch, Supp X ch ∧ FaceCancel X c ch ∧ Cov X o c ch
def TriangulationOfGeometricCombinatorial : Prop := Geo → Comb → OrientInv → TriangJ
end ArtinGalois.SmallTriangulationOrientation

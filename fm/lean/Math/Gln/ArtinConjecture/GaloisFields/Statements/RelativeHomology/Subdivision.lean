import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.BoundaryAndRefinement
import Gln.ArtinConjecture.GaloisFields.Statements.ChainIndependence.ShortRemainder
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.FactorFourRefinement
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble

def Refine4 : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (c : ℝ) (D : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
  X.Std → 0 < c → c < 1 / (2 * N) →
  (∀ σ ∈ D.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X σ) →
  (∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (f : (Fin (Fintype.card X.ι - 1) → X.Z) → ℤ),
      (∀ g t, f (fun a => X.vertexAction₂ g (t a)) = f t) → (∀ t, X.Bdc c (Finset.univ.image t) → f t = 0) →
      ∑ σ ∈ D.support, D σ * ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) = 0) →
  ∀ (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ) (R : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
    (∀ τ ∈ P.support, (∀ i, (τ i).1 ∈ X.cone) ∧ ∀ i j, (τ i).2 = (τ j).2) →
    (∀ σ ∈ R.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧
      X.Bdc c (Finset.univ.image σ)) →
    (∀ f : (Fin (Fintype.card X.ι) → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
      ∑ σ ∈ D.support, (D σ : ℂ) * f σ = 0 +
        ∑ τ ∈ P.support, (P τ : ℂ) * ∑ k : Fin (Fintype.card X.ι + 1),
          (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i)) +
        ∑ σ ∈ R.support, (R σ : ℂ) * f σ) →
  ∃ (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ) (R : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
    (∀ τ ∈ P.support, (∀ i, (τ i).1 ∈ X.cone) ∧ ∀ i j, (τ i).2 = (τ j).2) ∧
    (∀ σ ∈ R.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.FactorFourRemainder.Small4 X σ ∧
      ∀ i, X.Short c (σ i)) ∧
    ∀ f : (Fin (Fintype.card X.ι) → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
      ∑ σ ∈ D.support, (D σ : ℂ) * f σ = 0 +
        ∑ τ ∈ P.support, (P τ : ℂ) * ∑ k : Fin (Fintype.card X.ι + 1),
          (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i)) +
        ∑ σ ∈ R.support, (R σ : ℂ) * f σ

def FaceSplit : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (c : ℝ) (D : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
  X.Std → 0 < c → c < 1 / (2 * N) →
  (∀ σ ∈ D.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X σ) →
  (∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (f : (Fin (Fintype.card X.ι - 1) → X.Z) → ℤ),
      (∀ g t, f (fun a => X.vertexAction₂ g (t a)) = f t) → (∀ t, X.Bdc c (Finset.univ.image t) → f t = 0) →
      ∑ σ ∈ D.support, D σ * ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) = 0) →
  ∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1),
  ∃ B : (Fin (Fintype.card X.ι - 1) → X.Z) →₀ ℤ,
    (∀ τ ∈ B.support, (∀ i, (τ i).1 ∈ X.cone) ∧ (∀ i j, (τ i).2 = (τ j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X τ ∧
      X.Bdc c (Finset.univ.image τ)) ∧
    ∀ f : (Fin (Fintype.card X.ι - 1) → X.Z) → ℂ, (∀ g t, f (ArtinGalois.SmallTriangulationOrientation.tr X g t) = f t) →
      ∑ σ ∈ D.support, (D σ : ℂ) * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
          (-1 : ℂ) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) =
        ∑ τ ∈ B.support, (B τ : ℂ) * f τ

def SubCore : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (c : ℝ),
  X.Std → 0 < c → ∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1)
  (R : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (B : (Fin (Fintype.card X.ι - 1) → X.Z) →₀ ℤ),
  (∀ σ ∈ R.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧
    X.Bdc c (Finset.univ.image σ)) →
  (∀ τ ∈ B.support, (∀ i, (τ i).1 ∈ X.cone) ∧ (∀ i j, (τ i).2 = (τ j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X τ ∧
    X.Bdc c (Finset.univ.image τ)) →
  (∀ f : (Fin (Fintype.card X.ι - 1) → X.Z) → ℂ, (∀ g t, f (ArtinGalois.SmallTriangulationOrientation.tr X g t) = f t) →
    ∑ σ ∈ R.support, (R σ : ℂ) * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
        (-1 : ℂ) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) =
      ∑ τ ∈ B.support, (B τ : ℂ) * f τ) →
  ∃ (Q : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ) (R' : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
    (∀ τ ∈ Q.support, (∀ i, (τ i).1 ∈ X.cone) ∧ ∀ i j, (τ i).2 = (τ j).2) ∧
    (∀ σ ∈ R'.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.FactorFourRemainder.Small4 X σ ∧
      ∀ i, X.Short c (σ i)) ∧
    ∀ f : (Fin (Fintype.card X.ι) → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
      ∑ σ ∈ R.support, (R σ : ℂ) * f σ =
        ∑ τ ∈ Q.support, (Q τ : ℂ) * ∑ k : Fin (Fintype.card X.ι + 1),
          (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i)) +
        ∑ σ ∈ R'.support, (R' σ : ℂ) * f σ

def Refine4J : Prop := FaceSplit → SubCore → Refine4
def RelZero4J : Prop := ArtinGalois.RelativeBoundaryRefinement.RelativeBoundaryDecomposition → Refine4 → ArtinGalois.FactorFourHomologousChains.RelZero4
end ArtinGalois.FactorFourRefinement

import Gln.ArtinConjecture.GaloisFields.Statements.ChainIndependence.HomologousChains
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.HomologousChainsHadamardShortVectors
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
def HomChgT : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (c₁ : ℝ)
  (ch' : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
  X.Std → 0 < c → c < 1 / (2 * N) → X.IsFund o c ch → (∀ σ ∈ ch.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) →
  0 < c₁ → c₁ ≤ c → X.IsFund o c₁ ch' → (∀ σ ∈ ch'.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) →
  ∃ (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℂ) (R : (Fin (Fintype.card X.ι) → X.Z) →₀ ℂ),
    (∀ τ ∈ P.support, (∀ i, (τ i).1 ∈ X.cone) ∧ ∀ i j, (τ i).2 = (τ j).2) ∧
    (∀ σ ∈ R.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X σ ∧
      ∀ i, X.Short (1 / 2) (σ i)) ∧
    ∀ f : (Fin (Fintype.card X.ι) → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
      ∑ σ ∈ ch.support, (ch σ : ℂ) * f σ = ∑ σ ∈ ch'.support, (ch' σ : ℂ) * f σ +
        ∑ τ ∈ P.support, (P τ : ℂ) * ∑ k : Fin (Fintype.card X.ι + 1),
          (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i)) +
        ∑ σ ∈ R.support, (R σ : ℂ) * f σ
def HadamardShortLatticeVectorsAtPoint : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (z : X.Z) (d : ℕ) (v : Fin d → Fin N → K), X.Std → z.1 ∈ X.cone → (∀ i, Setup.InLat z.2.out (v i)) →
  (∀ i, X.scaleFreeLength z (v i) < 1) → ∃ x : Fin N → K, x ≠ 0 ∧ ∀ i, x ⬝ᵥ v i = 0
def HomologousChainsOfGeneralField : Prop := HomChgT → ArtinGalois.HomologousFundamentalChains.HomChg
def HadamardOfGeneralField : Prop := HadamardShortLatticeVectorsAtPoint → ArtinGalois.LabelledCapChange.HadamardShortLatticeVectorsSubspace
def IndependenceOfGeneralField : Prop := HomChgT → HadamardShortLatticeVectorsAtPoint → ArtinGalois.OneLevelIndependence.Indep
end ArtinGalois.HomologousChainsHadamardShortVectors

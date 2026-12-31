import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.BoundaryAndRefinement
import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.Realisation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.ConeIntegralRelativeDegree
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble

def IntFun : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ), X.Std → 0 < c →
  ∀ f : X.Z → ℂ, (∀ a, ContinuousOn (fun y => f (y, a)) X.cone) → (∀ g z, f (X.vertexAction₂ g z) = f z) →
    (∀ z, X.Short c z → f z = 0) →
  ∃ I : (Fin (Fintype.card X.ι) → X.Z) → ℂ, (∀ g σ, I (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = I σ) ∧
    (∀ σ : Fin (Fintype.card X.ι) → X.Z, (∀ i, (σ i).1 ∈ X.cone) → (∀ i j, (σ i).2 = (σ j).2) →
      I σ = (X.orient o σ : ℂ) *
        ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
          f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ))) ∧
    (∀ τ : Fin (Fintype.card X.ι + 1) → X.Z, (∀ i, (τ i).1 ∈ X.cone) → (∀ i j, (τ i).2 = (τ j).2) →
      ∑ k : Fin (Fintype.card X.ι + 1), (-1 : ℂ) ^ k.val * I (fun i => τ (k.succAbove i)) = 0) ∧
    (∀ σ : Fin (Fintype.card X.ι) → X.Z, (∀ i, (σ i).1 ∈ X.cone) → (∀ i j, (σ i).2 = (σ j).2) →
      X.Bdc c (Finset.univ.image σ) → I σ = 0)

def FundAll : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ), X.Std → 0 < c → c < 1 / (2 * N) →
  ∃ F : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ, X.IsFund o c F ∧ ∀ σ ∈ F.support, ArtinGalois.SmallTriangulationOrientation.Small X σ

def RelDeg : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (F D : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
  X.Std → 0 < c → c < 1 / (2 * N) → X.IsFund o c F → (∀ σ ∈ F.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) →
  (∀ σ ∈ D.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X σ) →
  (∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (f : (Fin (Fintype.card X.ι - 1) → X.Z) → ℤ),
      (∀ g t, f (fun a => X.vertexAction₂ g (t a)) = f t) → (∀ t, X.Bdc c (Finset.univ.image t) → f t = 0) →
      ∑ σ ∈ D.support, D σ * ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) = 0) →
  ∃ (k : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → ℤ) (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ) (R : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
    (∀ (g : GL (Fin N) K) b, k (iK K N g • b) = k b) ∧
    (∀ τ ∈ P.support, (∀ i, (τ i).1 ∈ X.cone) ∧ ∀ i j, (τ i).2 = (τ j).2) ∧
    (∀ σ ∈ R.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧
      X.Bdc c (Finset.univ.image σ)) ∧
    ∀ f : (Fin (Fintype.card X.ι) → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
      ∑ σ ∈ D.support, (D σ : ℂ) * f σ = ∑ σ ∈ F.support, ((k (X.tag σ) * F σ : ℤ) : ℂ) * f σ +
        ∑ τ ∈ P.support, (P τ : ℂ) * ∑ k : Fin (Fintype.card X.ι + 1),
          (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i)) +
        ∑ σ ∈ R.support, (R σ : ℂ) * f σ

def IntDet : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (F : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (k : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → ℤ),
  X.Std → 0 < c → c < 1 / (2 * N) → X.IsFund o c F → (∀ (g : GL (Fin N) K) b, k (iK K N g • b) = k b) →
  (∀ (D₀ : Set X.Z), X.IsStrictFundamentalDomain D₀ → ∀ f : X.Z → ℂ, (∀ a, ContinuousOn (fun y => f (y, a)) X.cone) →
      (∀ g z, f (X.vertexAction₂ g z) = f z) → (∀ z, X.Short c z → f z = 0) →
      ∑ σ ∈ F.support, ((k (X.tag σ) * F σ : ℤ) : ℂ) * ((X.orient o σ : ℂ) *
        ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
          f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ))) = 0) →
  ∀ σ ∈ F.support, k (X.tag σ) = 0


def SimplexConeIntegral {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι)
    (f : X.Z → ℂ) (σ : Fin (Fintype.card X.ι) → X.Z) : ℂ :=
  if (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) then (X.orient o σ : ℂ) *
        ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
          f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) else 0

def IntInv : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (f : X.Z → ℂ), X.Std → 0 < c →
  (∀ a, ContinuousOn (fun y => f (y, a)) X.cone) → (∀ g z, f (X.vertexAction₂ g z) = f z) → (∀ z, X.Short c z → f z = 0) →
  ∀ (g : GL (Fin N) K) σ, SimplexConeIntegral X o f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = SimplexConeIntegral X o f σ

def ConeIntegralCocycle : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (f : X.Z → ℂ), X.Std → 0 < c →
  (∀ a, ContinuousOn (fun y => f (y, a)) X.cone) → (∀ g z, f (X.vertexAction₂ g z) = f z) → (∀ z, X.Short c z → f z = 0) →
  ∀ τ : Fin (Fintype.card X.ι + 1) → X.Z, (∀ i, (τ i).1 ∈ X.cone) → (∀ i j, (τ i).2 = (τ j).2) →
    ∑ k : Fin (Fintype.card X.ι + 1), (-1 : ℂ) ^ k.val * SimplexConeIntegral X o f (fun i => τ (k.succAbove i)) = 0


def BumpEx : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (c : ℝ),
  X.Std → 0 < c → c < 1 / (2 * N) → ∃ D₀ : Set X.Z, X.IsStrictFundamentalDomain D₀ ∧ ∀ b : FiniteAdelicGeneralLinear₂ K N ⧸ X.U,
    ∃ f : X.Z → ℂ, (∀ a, ContinuousOn (fun y => f (y, a)) X.cone) ∧ (∀ g z, f (X.vertexAction₂ g z) = f z) ∧
      (∀ z, X.Short c z → f z = 0) ∧
      ∫ z in X.slab D₀ ∩ {z | ∃ g : GL (Fin N) K, z.2 = iK K N g • b}, f z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ ≠ 0
def RelBoundaryOfRelDegree : Prop := RelDeg → ArtinGalois.FundamentalChainRealization.SmallFund → BumpEx → ArtinGalois.RelativeBoundaryRefinement.RelativeBoundaryDecomposition
end ArtinGalois.ConeIntegralRelativeDegree

import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.TruncationTriangulation
import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.PolyhedralFanStatements
import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.TopDegree
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.RelativeCycleDegree
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def RelCyc (X : Setup K N) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : Prop :=
  ∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (f : (Fin (Fintype.card X.ι - 1) → X.Z) → ℤ),
    (∀ g t, f (fun a => X.vertexAction₂ g (t a)) = f t) → (∀ t, X.Bdc c (Finset.univ.image t) → f t = 0) →
    ∑ σ ∈ ch.support, ch σ * ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) = 0

def IsChainInConeComponent (X : Setup K N) (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ) : Prop :=
  ∀ τ ∈ P.support, (∀ i, (τ i).1 ∈ X.cone) ∧ ∀ i j, (τ i).2 = (τ j).2

def IsBoundarySimplexChain (X : Setup K N) (c : ℝ) (R : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : Prop :=
  ∀ σ ∈ R.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ X.Bdc c (Finset.univ.image σ)

def IsSmallChain (X : Setup K N) (D : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : Prop :=
  ∀ σ ∈ D.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X σ

def chainPairing (X : Setup K N) (D : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (f : (Fin (Fintype.card X.ι) → X.Z) → ℂ) : ℂ :=
  ∑ σ ∈ D.support, (D σ : ℂ) * f σ

def boundaryPairing (X : Setup K N) (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ) (f : (Fin (Fintype.card X.ι) → X.Z) → ℂ) : ℂ :=
  ∑ τ ∈ P.support, (P τ : ℂ) * ∑ k : Fin (Fintype.card X.ι + 1), (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i))

def TriAll : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ), X.Std → 0 < c → c < 1 / (2 * N) →
  ∃ T R, ArtinGalois.SmallTriangulationOrientation.TriData X o c T R

def Approx : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (T : Set (Fin (Fintype.card X.ι) → X.Z))
  (R : Finset (Fin (Fintype.card X.ι) → X.Z)) (D : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
  X.Std → 0 < c → c < 1 / (2 * N) → ArtinGalois.SmallTriangulationOrientation.TriData X o c T R → IsSmallChain X D → RelCyc X c D →
  ∃ (a : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ)
    (Rb : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
    a.support ⊆ R ∧ RelCyc X c a ∧ IsChainInConeComponent X P ∧ IsBoundarySimplexChain X c Rb ∧
    ∀ f : (Fin (Fintype.card X.ι) → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
      chainPairing X D f = chainPairing X a f + boundaryPairing X P f + chainPairing X Rb f

def RelativeCycleConnectedness : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (T : Set (Fin (Fintype.card X.ι) → X.Z))
  (R : Finset (Fin (Fintype.card X.ι) → X.Z)) (a : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
  X.Std → 0 < c → c < 1 / (2 * N) → ArtinGalois.SmallTriangulationOrientation.TriData X o c T R → a.support ⊆ R → RelCyc X c a →
  ∃ (k : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → ℤ) (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ) (Rb : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
    (∀ (g : GL (Fin N) K) b, k (iK K N g • b) = k b) ∧ IsChainInConeComponent X P ∧ IsBoundarySimplexChain X c Rb ∧
    ∀ f : (Fin (Fintype.card X.ι) → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
      chainPairing X a f = ∑ ρ ∈ R, ((k (X.tag ρ) * X.orient o ρ : ℤ) : ℂ) * f ρ + boundaryPairing X P f + chainPairing X Rb f

def FundRep : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (T : Set (Fin (Fintype.card X.ι) → X.Z))
  (R : Finset (Fin (Fintype.card X.ι) → X.Z)) (F : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (k : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → ℤ),
  X.Std → 0 < c → c < 1 / (2 * N) → ArtinGalois.SmallTriangulationOrientation.TriData X o c T R → X.IsFund o c F →
  (∀ σ ∈ F.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) → (∀ (g : GL (Fin N) K) b, k (iK K N g • b) = k b) →
  ∃ (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ) (Rb : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
    IsChainInConeComponent X P ∧ IsBoundarySimplexChain X c Rb ∧
    ∀ f : (Fin (Fintype.card X.ι) → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
      ∑ σ ∈ F.support, ((k (X.tag σ) * F σ : ℤ) : ℂ) * f σ =
        ∑ ρ ∈ R, ((k (X.tag ρ) * X.orient o ρ : ℤ) : ℂ) * f ρ + boundaryPairing X P f + chainPairing X Rb f

def RelDegJ : Prop := ArtinGalois.TFan.PFanRays → Approx → RelativeCycleConnectedness → ArtinGalois.ConeIntegralRelativeDegree.BumpEx → ArtinGalois.ConeIntegralRelativeDegree.RelDeg
end ArtinGalois.RelativeCycleDegree

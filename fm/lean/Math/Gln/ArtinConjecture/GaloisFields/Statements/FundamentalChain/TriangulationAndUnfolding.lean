import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.FundamentalClass
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.FundamentalChainSplit
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def Supp (X : Setup K N) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : Prop :=
  ∀ σ ∈ ch.support, (∀ i, (σ i).1 ∈ X.cone) ∧ ∀ i j, (σ i).2 = (σ j).2

def Cycle (X : Setup K N) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : Prop :=
  ∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (f : (Fin (Fintype.card X.ι - 1) → X.Z) → ℤ),
    (∀ g t, f (fun a => X.vertexAction₂ g (t a)) = f t) → (∀ t, X.Bdc c (Finset.univ.image t) → f t = 0) →
    ∑ σ ∈ ch.support, ch σ * ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) = 0

def Integ (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ)
    (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : Prop :=
  ∀ (D : Set X.Z), X.IsStrictFundamentalDomain D → ∀ f : X.Z → ℂ, (∀ a, ContinuousOn (fun y => f (y, a)) X.cone) →
    (∀ g z, f (X.vertexAction₂ g z) = f z) →
    (∀ z, X.Short c z → f z = 0) →
    ∑ σ ∈ ch.support, (ch σ * X.orient o σ : ℤ) *
      ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
        f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) =
    ∫ z in X.slab D, f z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ

def FaceCancel (X : Setup K N) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : Prop :=
  ∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (t : Fin (Fintype.card X.ι - 1) → X.Z),
    ¬ X.Bdc c (Finset.univ.image t) →
    ∑ σ ∈ ch.support, ch σ * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
      (if ∃ g, (fun a => σ (e ▸ k.succAbove a)) = fun a => X.vertexAction₂ g (t a) then ((-1) ^ k.val : ℤ) else 0) = 0

def hits (X : Setup K N) (σ : Fin (Fintype.card X.ι) → X.Z) (z : X.Z) : Set (GL (Fin N) K) :=
  {g | (X.vertexAction₂ g z).1 ∈ X.openSimplexCone σ ∧ (X.vertexAction₂ g z).2 = X.tag σ}

def Cov (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ)
    (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : Prop :=
  (∀ σ ∈ ch.support, ∀ z : X.Z, z.1 ∈ X.cone → (hits X σ z).Finite) ∧
  ∀ᵐ z ∂X.μ, z.1 ∈ X.cone → ¬ X.Short c z →
    ∑ σ ∈ ch.support, ch σ * X.orient o σ * ((hits X σ z).ncard : ℤ) = 1

def TruncCpt : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N), X.Std → ∀ c : ℝ, 0 < c →
  ∃ (C : Set X.H) (A : Finset (FiniteAdelicGeneralLinear₂ K N)), IsCompact C ∧ C ⊆ X.cone ∧
    ∀ z : X.Z, z.1 ∈ X.cone → 1 ≤ X.m z → X.m z ≤ Real.exp 1 → ¬ X.Short c z →
      ∃ g : GL (Fin N) K, ∃ x ∈ C, ∃ a ∈ A, X.vertexAction₂ g z = (x, QuotientGroup.mk a)

def Triang : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι), X.Std → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ →
      ∃ ch, Supp X ch ∧ FaceCancel X c ch ∧ Cov X o c ch

def Unfold : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
    X.Std → 0 < c → Supp X ch → Cov X o c ch → Integ X o c ch

def RelCycle : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (c : ℝ)
    (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ), FaceCancel X c ch → Cycle X c ch

def TriangJ : Prop := TruncCpt → Triang
def FundamentalChainOfTriangulation : Prop := Triang → Unfold → RelCycle → ArtinGalois.Z.FundChain

end ArtinGalois.FundamentalChainSplit

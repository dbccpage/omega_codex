import Gln.ArtinConjecture.AllFields.GammaSpaces.TateEquivalence.Defs
open CategoryTheory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

section
variable {A : Type 1} [Category.{0} A] [Abelian A]

def FiniteProjectiveDimension₂.IsCone {K L : ChainComplex A ℕ} (f : K ⟶ L) (N : ChainComplex A ℕ) : Prop :=
  ∃ (L' : ChainComplex A ℕ) (i : K ⟶ L') (q : L' ⟶ L) (π : L' ⟶ N) (w : i ≫ π = 0), i ≫ q = f ∧ QuasiIso q ∧ (ShortComplex.mk i π w).ShortExact

lemma FiniteProjectiveDimension₂.isCone_of_shortExact {S : ShortComplex (ChainComplex A ℕ)} (h : S.ShortExact) : FiniteProjectiveDimension₂.IsCone S.f S.X₃ :=
  ⟨_, S.f, 𝟙 _, S.g, S.zero, Category.comp_id _, inferInstance, h⟩

variable [HasDerivedCategory.{1} A]

def FiniteProjectiveDimension₂.der : ChainComplex A ℕ ⥤ DerivedCategory A := ComplexShape.embeddingDownNat.extendFunctor _ ⋙ DerivedCategory.Q

def FiniteProjectiveDimension₂.ExtZero (K : ChainComplex A ℕ) (n : ℕ) (M : A) : Prop := ∀ g : FiniteProjectiveDimension₂.der.obj K ⟶ (DerivedCategory.singleFunctor A (-n)).obj M, g = 0

def FiniteProjectiveDimension₂.ProjectiveDimensionLE₂ (K : ChainComplex A ℕ) (d : ℕ) : Prop := ∀ n, d < n → ∀ M, FiniteProjectiveDimension₂.ExtZero K n M

def DerivedConeFiniteProjDim {X Y : DerivedCategory A} (φ : X ⟶ Y) : Prop :=
  ∃ d : ℤ, ∀ j ≤ d, ∀ M, Function.Bijective fun g : Y ⟶ (DerivedCategory.singleFunctor A j).obj M => φ ≫ g
end

variable {R : Type} [CommRing R]

lemma finPd_iff_D {I : Type} [SmallCategory I] {P Q : I ⥤ ChainComplex (ModuleCat.{0} R) ℕ} (f : P ⟶ Q) :
    ConeFiniteProjDim f ↔ DerivedConeFiniteProjDim ((complexToDerived R I).map f) := Iff.rfl

namespace FiniteProjectiveDimension₂
variable (p : ℕ) {K L : ChainComplex (ModuleCat.{0} R) ℕ} (σ : K ⟶ K) (τ : L ⟶ L)

def per {E : Type} [Ring E] (s : E) (a : ℕ) : E := if Even a then s - 1 else ∑ j ∈ Finset.range p, s ^ j

def borel₂ (n : ℕ) (x : ∀ i, K.X i) (i : ℕ) : K.X i :=
  (-1 : ℤ) ^ (n + i) • K.d (i + 1) i (x (i + 1)) + per (E := Module.End R (K.X i)) p (σ.f i).hom (n + i) (x i)

def BorelHomologyInjective (n : ℕ) (f : K ⟶ L) : Prop := ∀ x y, (∀ i ≤ n, borel₂ p σ n x i = 0) → (∀ i ≤ n + 1, borel₂ p τ (n + 1) y i = f.f i (x i)) →
  ∃ w, ∀ i ≤ n + 1, borel₂ p σ (n + 1) w i = x i

def BorelHomologySurjective (n : ℕ) (f : K ⟶ L) : Prop := ∀ y, (∀ i ≤ n, borel₂ p τ n y i = 0) →
  ∃ x w, (∀ i ≤ n, borel₂ p σ n x i = 0) ∧ ∀ i ≤ n + 1, f.f i (x i) = y i + borel₂ p τ (n + 1) w i

end FiniteProjectiveDimension₂
end ArtinAllFields.GammaSpaceModel

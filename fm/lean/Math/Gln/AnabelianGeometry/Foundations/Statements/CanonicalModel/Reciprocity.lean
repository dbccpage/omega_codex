import Mathlib
import Gln.AnabelianGeometry.Foundations.FuchsianUniformization.Statement
noncomputable section
open UpperHalfPlane NumberField IsDedekindDomain
open scoped MatrixGroups
namespace PadicSections.Fuchs
abbrev FiniteAdelesOf₂ (L : Type) [Field L] [NumberField L] : Type := FiniteAdeleRing (𝓞 L) L
abbrev FiniteAdelicQuaternionAlgebra {L : Type} [Field L] [NumberField L] (a b : L) : Type := QuaternionAlgebra (FiniteAdelesOf₂ L) (algebraMap L _ a) 0 (algebraMap L _ b)
abbrev Qb : Type := algebraicClosure ℚ ℂ
section D
variable {L M : Type} [Field L] [NumberField L] [Field M] [Algebra ℂ M] {a b : L}
def co (y : FiniteAdelicQuaternionAlgebra a b) : Fin 4 → FiniteAdelesOf₂ L := ![y.re, y.imI, y.imJ, y.imK]
def IsIntegralQuaternion (y : FiniteAdelicQuaternionAlgebra a b) : Prop := ∀ i v, co y i v ∈ v.adicCompletionIntegers L
def IsQuaternionUnitOneModLevel (N : ℕ) (y : (FiniteAdelicQuaternionAlgebra a b)ˣ) : Prop := ∃ z z', IsIntegralQuaternion z ∧ IsIntegralQuaternion z' ∧ y.1 = 1 + N • z ∧ (y⁻¹).1 = 1 + N • z'
def mr (τ : L →+* ℝ) (b : L) (s : ℝ) (x : Fin 4 → L) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![τ (x 0) + τ (x 1) * s, τ b * (τ (x 2) + τ (x 3) * s); τ (x 2) - τ (x 3) * s, τ (x 0) - τ (x 1) * s]
def IsRationalImage (τ : L →+* ℝ) (s : ℝ) (x : Fin 4 → L) (γ : (FiniteAdelicQuaternionAlgebra a b)ˣ) (g : SL(2, ℝ)) : Prop :=
  (∀ i, co γ.1 i = algebraMap L _ (x i)) ∧ ∃ c : ℝ, g.1 = c • mr τ b s x
def IsTowerMeromorphicFunction (X : MeromorphicFunctionField₂ M) (τ : L →+* ℝ) (s : ℝ) (φ : (FiniteAdelicQuaternionAlgebra a b)ˣ → M) : Prop :=
  (∀ x γ g y, IsRationalImage τ s x γ g → φ (γ * y) = X.act g (φ y)) ∧ (∀ y z, (∃ r, z.1 = algebraMap (FiniteAdelesOf₂ L) _ r) → φ (y * z) = φ y) ∧
    ∃ N ≠ 0, ∀ y u, IsQuaternionUnitOneModLevel N u → φ (y * u) = φ y
def FixesRealEmbedding (τ : L →+* ℝ) (σ : ℂ ≃+* ℂ) : Prop := ∀ c : L, σ (τ c : ℝ) = (τ c : ℝ)
end D
def CanonicalModelReciprocity : Prop := ∀ (L M : Type) [Field L] [NumberField L] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (τ : L →+* ℝ) (τ' : L →+* Qb) (a b : 𝓞 L) (s : ℝ),
  IsTotallyReal L → (∀ x, (τ' x : ℂ) = τ x) → s ^ 2 = τ a → (∀ σ : L →+* ℝ, σ ≠ τ → σ a < 0 ∧ σ b < 0) →
  (∀ x : Fin 4 → 𝓞 L, x 0 ^ 2 - a * x 1 ^ 2 - b * x 2 ^ 2 + a * b * x 3 ^ 2 = 0 → x = 0) →
  ∃ (R : Subalgebra ℂ ((FiniteAdelicQuaternionAlgebra (a : L) b)ˣ → M)) (f : (ℂ ≃+* ℂ) → R ≃+* R), (∀ φ, φ ∈ R ↔ IsTowerMeromorphicFunction X τ s φ) ∧
    (∀ σ, FixesRealEmbedding τ σ → (∀ c φ, f σ (c • φ) = σ c • f σ φ) ∧ (∀ σ', FixesRealEmbedding τ σ' → f (σ * σ') = f σ * f σ') ∧
      ∀ w (φ φ' : R), (∀ y, φ'.1 y = φ.1 (y * w)) → ∀ y, (f σ φ').1 y = (f σ φ).1 (y * w)) ∧
    (∀ φ, ∃ J : Finset ℂ, ∀ σ, FixesRealEmbedding τ σ → (∀ c ∈ J, σ c = c) → f σ φ = φ) ∧
    ∀ (x : Fin 4 → L) (γ : (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) (g : SL(2, ℝ)) (h : ℍ) (j : Qb) (𝔭 : HeightOneSpectrum (𝓞 L)) (ρ : FiniteAdelesOf₂ L) (u : ValuationSubring Qb) (σ : Qb ≃+* Qb) (n : ℕ),
      IsRationalImage τ s x γ g → g • h = h → g 1 0 ≠ 0 → (j : ℂ) = mr τ b s x 1 0 * (h : ℂ) + mr τ b s x 1 1 →
      (∀ c d : L, u.valuation (τ' c * j + τ' d) < 1 ↔ Valued.v ((algebraMap L _ c * ρ + algebraMap L _ d : FiniteAdelesOf₂ L) 𝔭) < 1) →
      (∀ c, σ (τ' c) = τ' c) → (∀ z ∈ u, u.valuation (σ z - z ^ Ideal.absNorm 𝔭.asIdeal ^ n) < 1) →
      ∃ t : (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ, Commute t γ ∧ (∀ i v, v ≠ 𝔭 → co (t.1 - 1) i v = 0) ∧ (t.1 - 1) * (γ.1 - algebraMap _ _ ρ) = 0 ∧
        Valued.v ((t.1 * star t.1).re 𝔭) = WithZero.exp (-(n : ℤ)) ∧
        ∀ σ' : ℂ ≃+* ℂ, (∀ c : Qb, σ' c = σ c) → ∀ (φ : R) y (c : ℂ), X.HasMeromorphicValueAt (φ.1 y) h c → X.HasMeromorphicValueAt ((f σ' φ).1 (t * y)) h (σ' c)
end PadicSections.Fuchs

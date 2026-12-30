import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.NonInnerCorner
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActions.SkewTerms

noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal Matrix

def DeepTermsSmall : Prop := ∀ (l g : ℕ) [Fact l.Prime] (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (O : Subring (Kb l)) (x : J g → A) (w : ℕ) (c' : Kb l) (Q : Matrix (J g) (J g) (Kb l)), 1 ≤ g → 2 ≤ w →
  IsScaledSimilitudeImage U O x ((l : Kb l) ^ w) c' Q → ∀ (k : ℤ) (n : ℕ) (y : A), (∀ n' : ℕ, U.IsPowMulIntegralModDegree O k n' y) → y ∈ U.Fi n →
    ∃ y' ∈ U.AdicClosureOfPolynomials O x, y = (l : Kb l) ^ (k + n * ((w : ℤ) - 1)) • y'
def Gen1 {g : ℕ} {A : Type} [Ring A] (i₀ : Fin g) (x : J g → A) : Set (Matrix (I0 i₀) (I0 i₀) A) := {Z | (∃ i k : I0 i₀, Z = single i k 1) ∨ ∃ b, Z = diagonal fun _ => x b}
def IsMatrixRingFrame {l g : ℕ} [Fact l.Prime] {A : Type} [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) {z : Kb l} {i₀ : Fin g} (x : J g → A) (Y : Fin 4 → Matrix (I0 i₀) (I0 i₀) A)
    (R : Subalgebra (PadicIntAdjoin₂ z) (Matrix (I0 i₀) (I0 i₀) A)) {R₀ : Type} [Ring R₀] [Algebra (ZMod l) R₀] (D : CoefficientRingDerivationData l (PadicIntAdjoin₂ z) R R₀) (τ : R →ₗ[PadicIntAdjoin₂ z] (J g → PadicIntAdjoin₂ z)) : Prop :=
  (∀ Z, Z ∈ R ↔ ∀ i k, Z i k ∈ U.AdicClosureOfPolynomials (PadicIntAdjoin₂ z) x) ∧ (∀ Z : R, Z ∈ D.I ↔ ∀ i k, Z.1 i k ∈ U.Fi 1) ∧ (∀ a, (D.Y a).1 = Y a) ∧ HasInvariantKernelOnIdeal D τ ∧
  (∀ Z ∈ D.I, Z.1.trace - ∑ b, (τ Z b : Kb l) • x b ∈ U.Fi 2) ∧ (∀ Z : R, (∀ i k : I0 i₀, Z.1 = single i k 1 → D.h Z = 0) ∧
    (∀ b, (Z.1 = diagonal fun _ => x b) → D.h Z = Z) ∧ ∀ Z' : R, ∃ E : R, D.h (Z * Z') = D.h Z * Z' + Z * D.h Z' + (l : PadicIntAdjoin₂ z) ^ 2 • E)
def DegreeOneFirstOrderEstimate : Prop := ∀ (l g : ℕ) [Fact l.Prime] (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (z : Kb l) (m : ℕ) (i₀ : Fin g) (x : J g → A) (c : Kb l) (c' : PadicIntAdjoin₂ z) (Q : Matrix (J g) (J g) (Kb l)) (d n : ℕ) [NeZero d]
    (ν : I0 i₀ ≃ ZMod d) (t : Tm g d (Fin n)), l ≠ 3 → 4 ≤ g → IsPrimitiveRoot z (l ^ (m + 1)) → IsScaledSimilitudeImage U (PadicIntAdjoin₂ z) x c ((l : Kb l) ^ 2 * c') Q → t.Gen (ZMod l) →
  ∃ (R : Subalgebra (PadicIntAdjoin₂ z) (Matrix (I0 i₀) (I0 i₀) A)) (R₀ : Type) (_ : Ring R₀) (_ : Algebra (ZMod l) R₀) (D : CoefficientRingDerivationData l (PadicIntAdjoin₂ z) R R₀) (τ : R →ₗ[PadicIntAdjoin₂ z] (J g → PadicIntAdjoin₂ z)),
    IsMatrixRingFrame U x (fun a => (t.X x a).submatrix ν ν) R D τ
def ReadOnGenerators : Prop := ∀ (l g : ℕ) [Fact l.Prime] (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (z : Kb l) (i₀ : Fin g) (x : J g → A) (c : Kb l) (c' : PadicIntAdjoin₂ z) (Q : Matrix (J g) (J g) (Kb l)) (Y : Fin 4 → Matrix (I0 i₀) (I0 i₀) A)
    (R : Subalgebra (PadicIntAdjoin₂ z) (Matrix (I0 i₀) (I0 i₀) A)) (R₀ : Type) [Ring R₀] [Algebra (ZMod l) R₀] (D : CoefficientRingDerivationData l (PadicIntAdjoin₂ z) R R₀) (τ : R →ₗ[PadicIntAdjoin₂ z] (J g → PadicIntAdjoin₂ z)),
  IsScaledSimilitudeImage U (PadicIntAdjoin₂ z) x c ((l : Kb l) ^ 2 * c') Q → IsMatrixRingFrame U x Y R D τ → (∀ θ : Matrix (I0 i₀) (I0 i₀) A →ₐ[Kb l] Matrix (I0 i₀) (I0 i₀) A, (∀ (n : ℕ) (Z : Matrix (I0 i₀) (I0 i₀) A), (∀ i k, Z i k ∈ U.Fi n) → ∀ i k, θ Z i k ∈ U.Fi n) →
    ((∀ Z ∈ Gen1 i₀ x, θ Z ∈ R) → ∀ Z ∈ R, θ Z ∈ R) ∧ ((∀ Z ∈ Gen1 i₀ x, θ Z = Z) → ∀ Z, θ Z = Z)) ∧
  (∀ θ : R →ₐ[PadicIntAdjoin₂ z] R, (∀ Z : R, Z.1 ∈ Gen1 i₀ x → ∃ E : R, θ Z = Z + D.ϖ • E) → Function.Bijective θ) ∧
  ∀ θ : R ≃ₐ[PadicIntAdjoin₂ z] R, D.GG 0 θ → (∀ N : ℕ, (∀ Z : R, Z.1 ∈ Gen1 i₀ x → ∃ E : R, θ Z = Z + (l : PadicIntAdjoin₂ z) ^ N • E) → D.GG N θ) ∧
    ∀ (v : ℕ) (a : ℤ) (u : Fin 4 → ℤ), 2 ≤ v → (∀ Z : R, Z.1 ∈ Gen1 i₀ x → ∃ E : R, θ Z = Z + (l : PadicIntAdjoin₂ z) ^ v •
      (a • D.h Z + (∑ i, u i • D.Y i) * Z - Z * ∑ i, u i • D.Y i) + (l : PadicIntAdjoin₂ z) ^ (v + 2) • E) → D.IsFirstOrderDerivationExpansion v θ a u
def CyclicNumberingExists : Prop := ∀ (g d : ℕ) (i₀ : Fin g), 2 ≤ g → d + 2 = 2 * g → ∃ ν : I0 i₀ ≃ ZMod d, ∀ a, ν (fl a) = 1 - ν a
def DegreeOneSimilitude : Prop := ∀ (l g : ℕ) [Fact l.Prime] (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (x : J g → F) (ab : F → T0 l g) (m : F →* Aˣ), 1 ≤ g → IsSurfacePresentation₂ l x ab →
  IsMagnusEmbeddingMap U x m → (∀ f, (m f : A) - 1 - lin U (ab f) ∈ U.Fi 2) ∧ (∀ y, lin U y ∈ U.Fi 2 → y = 0) ∧ ∀ (φ : A →ₐ[Kb l] A) (R : Matrix (J g) (J g) ℤ_[l]), PreservesFiltration₂ U φ →
    (∀ y, φ (lin U y) - lin U (R *ᵥ y) ∈ U.Fi 2) → ∃ v : ℤ_[l], R * (of fun a b => (StandardSymplecticEntry a b : ℤ_[l])) * Rᵀ = v • of fun a b => (StandardSymplecticEntry a b : ℤ_[l])
def DeepTermsSmallReduction : Prop := AuxiliaryStatementTen → DeepTermsSmall
def DegreeOneFirstOrderReduction : Prop := AuxiliaryStatementTen → CyclotomicUniformizerExists → SkewTermMainProperty → DegreeOneFirstOrderEstimate
def ReadOnGeneratorsOf : Prop := AuxiliaryStatementTen → ReadOnGenerators
def NonInnerCornerOnAlgebraReduction : Prop := CyclotomicUniformizerExists → AuxiliaryStatementOne → SkewTermExists → CyclicNumberingExists → DegreeOneSimilitude → DeepTermsSmall → DegreeOneFirstOrderEstimate → ReadOnGenerators → NonInnerCornerRingLemma → NonInnerCornerOnAlgebra
def InnerOfInnerOnAlgebraOf : Prop := AuxiliaryStatementTen → WordAlgebraCenterTrivialStatement → InnerOfInnerOnAlgebra
def ThOf : Prop := AuxiliaryStatementTen → SurfaceAlgebraUnitEvaluation → InnerOfInnerOnAlgebra → SurfaceAlgebraWordProperty → AuxiliaryPrimeStatement₂
def DegreeOneTermsReachedOf : Prop := WeilWeightProperties → OtherWeightCocyclePrincipal → DegreeOneTermsReached

end OuterAction₂
end G
end PadicSections

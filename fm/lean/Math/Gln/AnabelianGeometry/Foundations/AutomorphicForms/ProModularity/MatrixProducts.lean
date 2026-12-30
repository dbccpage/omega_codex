import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.OpenSubgroups.PointConditions
import Gln.AnabelianGeometry.Foundations.Algebra.PowerSeriesCharts.ChartVariables

noncomputable section

namespace PadicSections
namespace G
namespace MarkedProTwoPresentation

open IsLocalRing Finset
open Classical
open scoped commutatorElement

def Hh {K : Type} [Field K] (l α β : ℤ) : M2 K :=
  !![(l : K), 0; 0, 1] * !![1, (α : K); 0, 1] * !![1, 0; (β : K), 1]

def MatrixConj₂ {K : Type} [Field K] (h A : M2 K) : M2 K := h * A * h⁻¹

def CommutatorTraceNeTwoLemma : Prop := ∀ (K : Type) [Field K] [CharZero K] (A B : GL (Fin 2) K),
  ((⁅A, B⁆ : GL (Fin 2) K) : M2 K).trace ≠ 2 →
    ((A : M2 K) * (B : M2 K) - (B : M2 K) * (A : M2 K)).det ≠ 0 ∧
      ∀ Z : M2 K, (∀ Y ∈ ({1, (A : M2 K), (B : M2 K), (A : M2 K) * (B : M2 K)} : Set (M2 K)),
        (Z * Y).trace = 0) → Z = 0

def ConjugateFamilyPolynomialLemma : Prop := ∀ (K : Type) [Field K] [CharZero K] (A B : M2 K) (G : MvPolynomial (Fin 3) K),
  (A * B - B * A).det ≠ 0 →
    (∀ l α β : ℤ, Odd l →
      MvPolynomial.eval ![MatrixConj₂ (Hh l α β) A 0 0, MatrixConj₂ (Hh l α β) B 0 0, MatrixConj₂ (Hh l α β) A 0 1] G = 0) →
    G = 0

def TraceDeterminantEquations {a d s : ℕ} {R : Type} [CommRing R] (χ : Fin a → R) (N : Fin s → ℕ) (A : MarkedGeneratorIndex a d s → M2 R) :
    Prop :=
  (∀ i, (A (fa i)).det = χ i) ∧ (∀ i, (A (ci i)).trace = 0 ∧ (A (ci i)).det = -1) ∧
    ∀ v, (A (ph v)).trace = 1 + (N v : R) ∧ (A (ph v)).det = (N v : R) ∧ (A (ta v)).trace = 2 ∧
      (A (ta v)).det = 1 ∧ (A (ph v) - ((N v : ℕ) : M2 R)) * (A (ta v) - 1) = 0

def TraceDeterminantEquationsLemma : Prop :=
  (∀ (a d s : ℕ) (R : Type) [CommRing R] (χ : Fin a → R) (N : Fin s → ℕ) (A : MarkedGeneratorIndex a d s → M2 R),
    GeneratorMatrixConditions χ N A → TraceDeterminantEquations χ N A) ∧
  ∀ (a d s : ℕ) (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    (χ : Fin a → O') (N : Fin s → ℕ) (A : MarkedGeneratorIndex a d s → M2 O'), TraceDeterminantEquations χ N A → GeneratorMatrixConditions χ N A

def ConjugationByRingAutomorphism : Prop := ForallMarkedProTwoPresentation fun O _ _ _ a d s _ _ Φ _ _ _ _ _ _ _ _ _ ρ =>
  ∀ h : GL (Fin 2) O, ∃ c : R0 O a d s ≃ₐ[O] R0 O a d s, ∀ f : Φ,
    (ρ f : M2 (R0 O a d s)).map c =
      ((Matrix.GeneralLinearGroup.map (algebraMap O (R0 O a d s)) h : GL (Fin 2) (R0 O a d s)) :
          M2 (R0 O a d s)) * (ρ f : M2 (R0 O a d s)) *
        ((Matrix.GeneralLinearGroup.map (algebraMap O (R0 O a d s)) h⁻¹ : GL (Fin 2) (R0 O a d s)) :
          M2 (R0 O a d s))

def MatrixProductsReduction : Prop := PowerSeriesDimensionFormula → ConjugationByRingAutomorphism

def PTOf2 : Prop := PowerSeriesDimensionFormula → IR → Cv → PowerSeriesIdealStatement → LocalDomainStatement → OrderedMatrixProductsStatement → CommutatorTraceNeTwoLemma → ConjugateFamilyPolynomialLemma → TraceDeterminantEquationsLemma → ConjugationByRingAutomorphism → PointConditionStatement

end MarkedProTwoPresentation
end G
end PadicSections

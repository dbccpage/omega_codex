import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.BoundedFunctionsLattice
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.InvariantQuotients

noncomputable section
namespace PadicSections
namespace G
namespace Kal
open Matrix Polynomial
def LastVariableExpansion : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T] (L : IntermediateField ℚ_[l] (Kb l)), FiniteDimensional ℚ_[l] L → ∀ c : ℝ, 0 ≤ c → ∀ f : Tor l (T × ℤ_[l]) → Kb l, Bd L c f ↔
  ∃ F : ℕ → Tor l T → Kb l, (∀ n, Bd L c (F n)) ∧ ∀ t, HasSum (fun n => F n (pb (AddMonoidHom.inl T ℤ_[l]) 1 t) * (t.1 (0, 1) - 1) ^ n) (f t)
def IntegralFunctionsCompleteLocal : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T] (L : IntermediateField ℚ_[l] (Kb l)), FiniteDimensional ℚ_[l] L → ∀ R : Subring (Tor l T → Kb l), (∀ f, f ∈ R ↔ Bd L 1 f) →
  ∃ I : Ideal R, (∀ f, f ∈ I ↔ ‖f.1 1‖ < 1) ∧ (∀ f, f ∉ I → IsUnit f) ∧ IsAdicComplete I R
def AuxiliaryStatementNine : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T], ∀ f ∈ BoundedTorsionFunctionAlgebra l (T × ℤ_[l]), f ≠ 0 → ∃ (L : IntermediateField ℚ_[l] (Kb l)) (x : Kb l) (e : T × ℤ_[l] →+ ℤ_[l]) (n : ℕ),
  FiniteDimensional ℚ_[l] L ∧ x ≠ 0 ∧ Bd L 1 (x • f) ∧ e (0, 1) = 1 ∧ ‖PowerSeries.coeff n (cf (x • f) 1 e)‖ = 1
def ExistsPadicGaloisElement : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : IntermediateField ℚ_[l] (Kb l)), FiniteDimensional ℚ_[l] L → ∃ c : ℕ, ∀ m a : ℕ, ∃ σ : Kb l ≃ₐ[L] Kb l,
  ∀ z : Kb l, z ^ l ^ m = 1 → σ z = z ^ (1 + l ^ c * a)
def LastVariableFirstProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T] (A : Subgroup (Tor l T)), (∀ k, ∃ t ∈ A, t ^ l ^ k ≠ 1) →
  ∃ (e : T →+ ℤ_[l]) (y : T), e y = 1 ∧ ∀ s, pb e 1 s ∈ A
def LastVariableSecondProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T], IsIntegrallyClosed (BoundedTorsionFunctionAlgebra l T)
def ExteriorPowerEigenvalues : Prop := ∀ (K I : Type) [Field K] [CharZero K] [IsAlgClosed K] [Fintype I] [DecidableEq I] (n : ℕ) (A : Matrix I I K) (c d : I → K) (v z : K)
  (P : K[X]) (τ : (Fin n → I) → K), c ≠ 0 → d ≠ 0 → d ⬝ᵥ c = 0 → A *ᵥ c = v • c → d ᵥ* A = d → A.charpoly = (X - C v) * (X - 1) * P → τ ≠ 0 →
  (∀ k (s : Equiv.Perm (Fin n)), τ (k ∘ s) = Equiv.Perm.sign s • τ k) → (∀ k i, τ k * c i = ∑ j, c (k j) * τ (Function.update k j i)) →
  (∀ k j, d ⬝ᵥ (fun i => τ (Function.update k j i)) = 0) → (∀ k, ∑ k' : Fin n → I, (∏ i, A (k i) (k' i)) * τ k' = z * τ k) →
  1 ≤ n ∧ ∃ x : Fin (n - 1) → K, (∀ i, P.IsRoot (x i)) ∧ z = v * ∏ i, x i
def WpOf : Prop := AdditiveGroupProposition → ConditionAtPrimeL → LastVariableExpansion → IntegralFunctionsCompleteLocal → AuxiliaryStatementNine → WeierstrassPreparationDivision
def BoundedFunctionOfWeierstrassDivision : Prop := AdditiveGroupProposition → LeadingFormsNoZeroDivisors → WeierstrassPreparationDivision → LatticeBoundedFunctionFirstProperty → LatticeBoundedFunctionSecondProperty ∧ LastVariableSecondProperty
def BoundedFunctionOfLastVariableExpansion : Prop := AdditiveGroupProposition → ConditionAtPrimeL → LeadingFormsNoZeroDivisors → LastVariableExpansion → WeierstrassPreparationDivision → LatticeBoundedFunctionFirstProperty → LastVariableSecondProperty → ExistsPadicGaloisElement → LastVariableFirstProperty → LatticeBoundedFunctionThirdProperty
def WeightOrderFormulaReduction : Prop := AdditiveGroupProposition → ConditionAtPrimeL → LeadingFormsNoZeroDivisors → WeilWeightProperties → EigenvalueOnForms → ExteriorPowerEigenvalues → WeightOrderFormula
def LastVariableSecondReduction : Prop := WeilWeightProperties → AdditiveGroupProposition → ConditionAtPrimeL → LeadingFormsNoZeroDivisors → LatticeBoundedFunctionFirstProperty → WeightSumRule → InvariantQuotientAuxiliary → CocycleMeetsSumRulePremises → WeightOrderFormula → LinearFamiliesDecomposableVectors → StableLineOverOriginProperty ∧ NoStableLineOverHyperplane
def LastVariableThirdReduction : Prop := WeilWeightProperties → AdditiveGroupProposition → ConditionAtPrimeL → LeadingFormsNoZeroDivisors → LatticeBoundedFunctionFirstProperty → AuxiliaryStatementEighteen → LatticeBoundedFunctionThirdProperty → WeightSumRule → InvariantQuotientAuxiliary → CocycleMeetsSumRulePremises → EigenvalueOnForms → StableLineOverOriginProperty → NoStableLineOverHyperplane → InvariantQuotientProperty
end Kal
end G
end PadicSections

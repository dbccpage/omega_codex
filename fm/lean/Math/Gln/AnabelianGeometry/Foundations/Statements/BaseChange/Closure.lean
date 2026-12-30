import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.SumsInFreeVariables
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
def RationalPointSumClosure : Prop := ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) [Fact C.p.Prime] (S S' : ValuationSubringSet K) (e : ℕ), IsAdmissibleCurveCoordinates C ka S → S ⊆ S' → S'.Finite → 1 ≤ e →
  (∀ s (h h' : ℕ → (Fin s → ClosureCoordinateTuple C) → HR.Qb), IsFiniteSumOfTermsOnPoints C S' e s 0 ∧ (IsFiniteSumOfTermsOnPoints C S e s h → IsFiniteSumOfTermsOnPoints C S' e s h) ∧ (IsFiniteSumOfTermsOnPoints C S' e s h → (IsFiniteSumOfTermsOnPoints C S' e s h' → IsFiniteSumOfTermsOnPoints C S' e s (h + h')) ∧
    ∀ a (g : HR.Qbˣ), Cyc a → IsFiniteSumOfTermsOnPoints C S' e s fun n x => a * (g : HR.Qb) ^ (n / e) * h n x)) ∧
  ∀ (h : ℕ → (Fin 2 → ClosureCoordinateTuple C) → HR.Qb) (tv : ℕ → (Fin 1 → ClosureCoordinateTuple C) → HR.Qb), IsFiniteSumOfTermsOnPoints C S' 1 2 h → IsFiniteSumOfTermsOnPoints C S' e 1 tv → IsFiniteSumOfTermsOnPoints C S' e 1 fun n x => ∑ᶠ y ∈ RationalChartPoints C S' n, h n ![x 0, y] * tv n fun _ => y
namespace ConstantExtensionBaseChange
def CurveCutOutByPolynomials := ForAllCurveCharts fun _ _ _ _ _ C _ S _ => (R0 C (Fin C.m) fun n z => if z ∈ RationalChartPoints C S n then 1 else 0) ∧ ∀ n, 1 ≤ n → (RationalChartPoints C S n).Finite
def B3 := All fun l _ ka K _ _ _ C _ S _ sq => ∀ (X : Ce ka K) (ta : Sys C l S) (T : Finset (P ka K)), (∀ x, x ∈ T ↔ x.1 ∈ S) → X.IsValidConstantExtension → ta.c = X.n → ta.d = 1 → (Set.range ta.ρ).Finite →
  let S' : ValuationSubringSet X.L := {V | V.comap (algebraMap K X.L) ∈ S}; ∃ χ : Sat X.kb X.L (PadicAlgCl l), Cusp 1 (sq ^ X.n) S' χ ∧ ∀ (A : Sat ka K (PadicAlgCl l)) (A' : Sat X.kb X.L (PadicAlgCl l)), IsSatakeBaseChange₂ X T A A' → ∀ n, 1 ≤ n →
    ∑ᶠ z ∈ RationalChartPoints C S (X.n * n), A.av C (X.n * n) z * ta.tr (X.n * n) z = (A'.mul χ.inv).sn S' n ∧
    ∀ z ∈ RationalChartPoints C S (X.n * n), ∃ V : P X.kb X.L, V.1 ∉ S' ∧ V.deg ∣ n ∧ A.av C (X.n * n) z * ta.tr (X.n * n) z = psm ((A'.mul χ.inv) V) (n / V.deg)
def SumClosureImplications : Prop := (FreeVariableSumClosure → CurveCutOutByPolynomials) ∧ (CurveCutOutByPolynomials → RationalPointSumClosure) ∧ (E0 → PointsAreDegreeOnePlaces → Rec → B2 ∧ B3) ∧ (RankinSelbergForAll → PointsAreDegreeOnePlaces → B1 → B2 → B3 → BaseChangeForAll)
end ConstantExtensionBaseChange
end PadicSections.G.FunctionFieldLanglands

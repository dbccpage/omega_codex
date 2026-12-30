import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.CoefficientRings
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
def HMu := All fun l _ ka K _ _ _ C _ S _ _ => ∀ (T : Finset (P ka K)) (j : ℕ) (ze : P ka K → PadicAlgClosure₃ l), (∀ x ∈ T, x.1 ∉ S ∧ ze x ^ C.p ^ j = 1) →
  ∃ mu : Sys C l S, mu.c = 1 ∧ mu.d = 1 ∧ (∀ g, mu.ρ g ^ C.p ^ j = 1) ∧ ∀ x ∈ T, mu.sat ka x = {ze x}
def HFm := All fun l _ ka K _ _ _ C _ S _ _ => ∀ (M : Finset (P ka K)) (pi : P ka K → Kˣ), (∀ x, x ∈ M ↔ x.1 ∈ S) → (∀ V, B.IsUnif V (pi V : K)) → ∃ m₀ : Sys C l S → ℕ, ∀ m ch D, 1 ≤ m → IsArtinSchreierCharacter l ka C S m ch D →
  ∃ gen om ψ, FunctionFieldLFunctionRoots.FunctionalEquationEnv gen (D - (2 * m) • FunctionFieldLFunctionRoots.fD M) om ψ pi ∧ ∀ mu : Sys C l S, mu.c = 1 → mu.d = 1 → (Set.range mu.ρ).Finite → m₀ mu ≤ m → ∃ ch' : FunctionFieldLFunctionRoots.Ide ka K →* (PadicAlgClosure₃ l)ˣ,
    FunctionFieldLFunctionRoots₂.PrD ((2 * m) • FunctionFieldLFunctionRoots.fD M) ch' ∧ (∀ V ∉ M, (ch.sat ka).mul (mu.sat ka) V = {(ch' (FunctionFieldLFunctionRoots.piE pi (Finsupp.single V 1)) : PadicAlgClosure₃ l)}) ∧
    ∀ z ∈ M, ∀ x : FunctionFieldLFunctionRoots.Ide ka K, (∀ V, V ≠ z → FunctionFieldLFunctionRoots.ideleComponentFamily x V = 1) → FunctionFieldLFunctionRoots₂.Og z (FunctionFieldLFunctionRoots.ideleComponentFamily x z - 1) m → (ch' x : PadicAlgClosure₃ l) = ψ (om (Pi.single z (FunctionFieldLFunctionRoots.ideleComponentFamily x z - 1)))
def CharacterFormulaImplication : Prop := Rec → A0 → G5 → HFm
def BrauerInductionImplication : Prop := B1 → Monomiality → E1 → E2 → CoefficientRingFirstCondition ∧ CoefficientRingSecondCondition ∧ CoefficientRingThirdCondition
def DualityOfReciprocalRoots : Prop := B1 → Monomiality → E1 → E2 → FieldOfCoverExists → Rec → FunctionFieldLFunctionRoots₂.HeckeReciprocalRoots → D1
def DualityImplication : Prop := E1 → LFunctionRationality → LFunctionDuality → D2 → DualityForAllSystems
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory

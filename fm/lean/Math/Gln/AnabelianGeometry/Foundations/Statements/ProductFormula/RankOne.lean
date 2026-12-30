import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.CoefficientRings
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Assembly
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
def R1u := All fun l _ ka K _ _ _ C _ S _ _ => ∃ m₀ : OpenNormalSubgroup (GK K) → ℕ, ∀ Rr : ValuationSubringSet K, Rr.Finite → Disjoint Rr S → (∃ V ∈ Rr, V ≠ ⊤) → ∃ a : CharacterExponentFunction l K, IsTamelyMultiplicativeExponent C.p Rr a ∧ ∀ N : OpenNormalSubgroup (GK K), ∀ m, m₀ N ≤ m →
  ∀ ch D, IsArtinSchreierCharacter l ka C S m ch D → ∃ (c₀ : GK K → PadicAlgClosureIntegers₅ l) (D' : ClosureValuationSubring K → ℤ), (∀ g, (c₀ g.1 : PadicAlgClosure₃ l) = (ch.ρ g).val.det) ∧ (∀ (x : P ka K) s, below s = x.1 → D' s = D x) ∧
    WildCharacterFrame C.p Rr S (WildInertiaOver C.p S ∩ N) c₀ D' ∧ TwistingFormulaBasicPairs C.p (PadicAlgClosure₃ l) Rr S (WildInertiaOver C.p S ∩ N) c₀ D' a
def RankOneProductFormulaImplication : Prop := Rec → FunctionFieldLFunctionRoots₂.HeckeReciprocalRoots → E1 → E2 → FieldOfCoverExists → TameCoverNormBound → DifferentInCovers → RamificationBound₃ → A0 → G5 → R1u
def UniformProductFormulaImplication : Prop := E1 → E2 → RepresentationOffPlacesProperty → PrimePowerCharacterReciprocity → ArtinSchreierExistence → LFunctionRationality → LFunctionDuality → R1u → CoefficientRingFirstCondition → CoefficientRingSecondCondition → CoefficientRingThirdCondition → CoefficientRingFourthCondition → UniformProductFormulaForAll
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory

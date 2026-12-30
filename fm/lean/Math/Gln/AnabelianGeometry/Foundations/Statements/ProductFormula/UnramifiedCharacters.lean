import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.CoefficientRings
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
def HeckeUnramifiedImpliesGaloisUnramified : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (pi : B.HPlace ka K → Kˣ) (M : Finset (B.HPlace ka K)) (f : B.HDiv ka K) (ch : FunctionFieldLFunctionRoots.Ide ka K →* (PadicAlgClosure₃ l)ˣ) (et : GK K →* (PadicAlgClosure₃ l)ˣ), (∀ V, B.IsUnif V (pi V : K)) →
  FunctionFieldLFunctionRoots₂.IsHeckeCharacterModDivisor f ch → FunctionFieldLFunctionRoots.GalOf pi M ch et → ∀ x, f x = 0 → ∀ s : ClosureValuationSubring K, below s = x.1 → ∀ i, InertAt i s → et i = 1
def RamificationImplication : Prop := E1 → FieldOfCoverExists → A0 → HeckeUnramifiedImpliesGaloisUnramified
def RecOf2 : Prop := FunctionFieldLFunctionRoots.GaloisCharacterReciprocity → FunctionFieldLFunctionRoots₂.RayClassCharLiftsToIdeles → PrimePowerCharacterReciprocity → HeckeUnramifiedImpliesGaloisUnramified → Rec
def CuspInertiaTraceImplication : Prop := CurveTraceFormula.Stmt → E1 → FieldOfCoverExists → RepresentationOffPlacesProperty → CuspInertiaGeneratorsBasis → TM
def ConductorInCoversImplication : Prop := E1 → FieldOfCoverExists → Rec → DifferentInCovers → TameCoverNormBound ∧ RamificationBound₃
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory

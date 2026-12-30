import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.Implications

universe u

namespace PadicSections
namespace V

open B

def CurveBasicProperties : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → (∃ g : ℕ, IsGenus k F g) ∧ (∀ V : HPlace k F, ∃ t : F, IsUnif V t) ∧
    (∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) ∧
    Module.finrank k (LSp (0 : HDiv k F)) = 1 ∧ Infinite (HPlace k F) ∧
    (∀ V : HPlace k F, V.deg = 1) ∧ Module.finrank F (KaehlerDifferential k F) = 1

def PrincipalDegreeZeroOfBaseFacts : Prop := CurveBasicProperties.{u} → RiemannRochAlgClosed.{u} → PrincipalDivisorDegreeZero₄.{u}

def HolomorphicFormsDimOfBasic : Prop := CurveBasicProperties.{u} → RiemannRochCanonical₂.{u} → HolomorphicFormsDimEqGenus.{u}

def NoVectorFieldOfBaseFacts : Prop := CurveBasicProperties.{u} → RiemannRochCanonical₂.{u} → NoRegularVectorField.{u}

def MovingLemmaOfRiemannRoch : Prop := CurveBasicProperties.{u} → RiemannRochAlgClosed.{u} → DivisorMovingLemma₂.{u}

def WeilPairingExistsOfReciprocity : Prop :=
  CurveBasicProperties.{u} → WeilReciprocity₂.{u} → DivisorMovingLemma₂.{u} → PrincipalDivisorDegreeZero₄.{u} → WeilPairingExists₂.{u}

def WeilPairingGaloisOfReciprocity : Prop := CurveBasicProperties.{u} → WeilReciprocity₂.{u} → DivisorMovingLemma₂.{u} → WeilPairingGaloisFormula.{u}

def WeilPairingLevelOfReciprocity : Prop := CurveBasicProperties.{u} → WeilReciprocity₂.{u} → DivisorMovingLemma₂.{u} → WeilPairingLevelCompat.{u}

end V
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.DivisorClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements

universe u

namespace PadicSections
namespace V

def PrincipalDegreeZeroOfRiemannRoch : Prop := RiemannRochAlgClosed.{u} → PrincipalDivisorDegreeZero₄.{u}

def HurwitzUnramifiedOfTame : Prop := HurwitzFormulaTame.{u} → HurwitzUnramified.{u}

def HolomorphicFormsDimOfRiemannRoch₂ : Prop := RiemannRochCanonical₂.{u} → HolomorphicFormsDimEqGenus.{u}

def NoVectorFieldOfRiemannRoch : Prop := RiemannRochCanonical₂.{u} → NoRegularVectorField.{u}

def PicTorsionStructureOfCount : Prop := TorsionStructureOfCard.{u} → Pic0TorsionCard.{u} → Pic0TorsionStructure.{u}

def MovingLemmaOfRiemannRoch₂ : Prop := RiemannRochAlgClosed.{u} → DivisorMovingLemma₂.{u}

def WeilPairingOfReciprocity : Prop := WeilReciprocity₂.{u} → DivisorMovingLemma₂.{u} → PrincipalDivisorDegreeZero₄.{u} → WeilPairingExists₂.{u}

def WeilPairingGaloisOfReciprocity₂ : Prop := WeilReciprocity₂.{u} → DivisorMovingLemma₂.{u} → WeilPairingGaloisFormula.{u}

def WeilPairingLevelsOfReciprocity : Prop := WeilReciprocity₂.{u} → DivisorMovingLemma₂.{u} → WeilPairingLevelCompat.{u}

end V
end PadicSections

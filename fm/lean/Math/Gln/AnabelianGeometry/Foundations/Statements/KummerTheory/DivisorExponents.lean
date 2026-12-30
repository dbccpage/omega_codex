import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData

def FunctionDivisorLemma : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → ∀ f ∈ ConstantFieldCompositum₄ p X, f ≠ 0 →
  ((fun w : ValuationSubring (HE.Cl K) => w.comap (ConstantFieldCompositum₄ p X).subtype) '' {w | w.valuation f ≠ 1}).Finite
def ConditionalFunctionDivisorLemma : Prop := Br → FunctionDivisorLemma
def DivisorExponentOfPBasisBound : Prop := PBasisDiscreteValuationBound → OrderSumZeroInequality → DivisorsDetectExponents → FiniteSetOfPlacesExists → FunctionDivisorLemma → EtQ → K4


end AffineCurveCorrespondences
end G
end PadicSections

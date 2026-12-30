import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Statements

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

def ConstantValueOneUnconditional (q : ℕ) : Prop :=
  ConstantValueOne.{u} q

def InfiniteOrderEqZeroImplication (q : ℕ) : Prop :=
  ValueZPowUniformizer.{u} q → InfiniteOrderEqZero.{u} q

def FrobeniusTermOrderGeImplication (q : ℕ) : Prop :=
  ValueZPowUniformizer.{u} q → FrobeniusTermOrderGe.{u} q

def FrobeniusCoeffUniqueImplication (q : ℕ) : Prop :=
  FrobeniusTermOrderGe.{u} q → InfiniteOrderEqZero.{u} q → FrobeniusCoeffUnique.{u} q

def FormsSpannedByDUniformizerImplication (q : ℕ) : Prop :=
  FrobeniusUniformizerPowersSpan.{u} q → FormsSpannedByDUniformizer.{u} q

def DUniformizerNeZeroImplication (q : ℕ) : Prop :=
  FrobeniusUniformizerPowersSpan.{u} q → FrobeniusCoeffUnique.{u} q → DUniformizerNeZero.{u} q

def CartierTopCoeffFormulaUnconditional (q : ℕ) : Prop :=
  CartierTopCoeffFormula.{u} q

def CartierExistsOfUniformizerImplication (q : ℕ) : Prop :=
  FrobeniusUniformizerPowersSpan.{u} q → FrobeniusCoeffUnique.{u} q → FormsSpannedByDUniformizer.{u} q → DUniformizerNeZero.{u} q → CartierTopCoeffFormula.{u} q → CartierExistsOfUniformizer.{u} q

def CartierDividesOrderImplication (q : ℕ) : Prop :=
  FrobeniusUniformizerPowersSpan.{u} q → ValueZPowUniformizer.{u} q → FrobeniusTermOrderGe.{u} q → CartierTopCoeffFormula.{u} q → CartierDividesOrder.{u} q

def BoundedPoleFormsSpanEqUnconditional (q : ℕ) : Prop :=
  BoundedPoleFormsSpanEq.{u} q

def CartierMapsBoundedPolesImplication (q : ℕ) : Prop :=
  CartierDividesOrder.{u} q → BoundedPoleFormsSpanEq.{u} q → CartierMapsBoundedPoles.{u} q

def DerivIntegralOfIntegralImplication (q : ℕ) : Prop :=
  FrobeniusUniformizerPowersSpan.{u} q → ValueZPowUniformizer.{u} q → FrobeniusTermOrderGe.{u} q → DerivIntegralOfIntegral.{u} q

def LocalExpansionUniqueImplication (q : ℕ) : Prop :=
  ConstantValueOne.{u} q → LocalExpansionUnique.{u} q

def FormEqZeroOfCoeffsImplication (q : ℕ) : Prop :=
  InfiniteOrderEqZero.{u} q → FormEqZeroOfCoeffs.{u} q

def CartierExpansionExistsImplication (q : ℕ) : Prop :=
  FrobeniusUniformizerPowersSpan.{u} q → ValueZPowUniformizer.{u} q → FrobeniusTermOrderGe.{u} q → CartierTopCoeffFormula.{u} q → CartierExpansionExists.{u} q

def QthPowerOfDEqZeroImplication (q : ℕ) : Prop :=
  FrobeniusUniformizerPowersSpan.{u} q → FrobeniusCoeffUnique.{u} q → DUniformizerNeZero.{u} q → FormsSpannedByDUniformizer.{u} q → QthPowerOfDEqZero.{u} q

def CartierFixesDlogUnconditional (q : ℕ) : Prop :=
  CartierFixesDlog.{u} q

def DlogProdZPowUnconditional (q : ℕ) : Prop :=
  DlogProdZPow.{u} q

def DivisorOfQthRootUnconditional (q : ℕ) : Prop :=
  DivisorOfQthRoot.{u} q

def DivisorProdZPowUnconditional (q : ℕ) : Prop :=
  DivisorProdZPow.{u} q

def FrobeniusFixedPrimeFieldUnconditional (q : ℕ) : Prop :=
  FrobeniusFixedPrimeField₂.{u} q

def BoundedPoleFormsMulUnconditional (q : ℕ) : Prop :=
  BoundedPoleFormsMul.{u} q

def CartierCommPullbackImplication (q : ℕ) : Prop :=
  OCaInPlace.{u} q → FrobeniusUniformizerPowersSpan.{u} q → FormsSpannedByDUniformizer.{u} q → CartierTopCoeffFormula.{u} q → CartierCommPullback.{u} q

def CyclicCoverFormsIndepPrimeImplication (q : ℕ) : Prop :=
  OCaInPlace.{u} q → FormPullbackInjPrimeDeg.{u} q → FormsSpannedByDUniformizer.{u} q → DUniformizerNeZero.{u} q → CyclicCoverFormsIndepPrime.{u} q

def CartierIndexExistsUnconditional (q : ℕ) : Prop :=
  CartierIndexExists q

def NewFormDecompositionUnconditional (q : ℕ) : Prop :=
  NewFormDecomposition.{u} q

def CartierExistsImplication (q : ℕ) : Prop :=
  OCaInPlace.{u} q → CartierExistsOfUniformizer.{u} q → CartierOperatorExists₂.{u} q

def CartierSeriesImplication (q : ℕ) : Prop :=
  CartierExpansionExists.{u} q → LocalExpansionUnique.{u} q → DUniformizerNeZero.{u} q → CartierOnExpansions.{u} q

def CartierSpanImplication (q : ℕ) : Prop :=
  CartierExistsOfUniformizer.{u} q → CartierExpansionExists.{u} q → FormEqZeroOfCoeffs.{u} q → CartierCoefficientsSpan.{u} q

def DlogHolomorphicImplication (q : ℕ) : Prop :=
  ValueZPowUniformizer.{u} q → DerivIntegralOfIntegral.{u} q → DlogHolomorphic.{u} q

def DlogIndependentImplication (q : ℕ) : Prop :=
  OCaInPlace.{u} q → CartierExistsOfUniformizer.{u} q → CartierFixesDlog.{u} q → FrobeniusFixedPrimeField₂.{u} q → DlogProdZPow.{u} q → QthPowerOfDEqZero.{u} q → DivisorOfQthRoot.{u} q → DivisorProdZPow.{u} q → DlogIndependent.{u} q

def CartierNewFormsImplication (q : ℕ) : Prop :=
  OCaInPlace.{u} q → CartierExistsOfUniformizer.{u} q → CartierMapsBoundedPoles.{u} q → CartierCommPullback.{u} q → CyclicCoverFormsIndepPrime.{u} q → CartierIndexExists q → BoundedPoleFormsMul.{u} q → NewFormDecomposition.{u} q → BoundedPoleFormsSpanEq.{u} q → CartierInjectiveOnNewForms.{u} q

end Z
end PadicSections

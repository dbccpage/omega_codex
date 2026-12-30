import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.MultiplicativeSenFunction

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt MvPowerSeries Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev padicComplexSeriesOneVar : Type := MvPowerSeries (Fin 1) ℂ_[p]

def oneVarCoeff (k : ℕ) (f : padicComplexSeriesOneVar p) : ℂ_[p] := MvPowerSeries.coeff (Finsupp.single 0 k) f

def oneVarSeriesEval (x : ℂ_[p]) (f : padicComplexSeriesOneVar p) : ℂ_[p] := ∑' k : ℕ, oneVarCoeff p k f * x ^ k

abbrev openUnitDiscFunctions : Subring (padicComplexSeriesOneVar p) := openPolydiscFunctions ℂ_[p] 1

def isIntegralSeriesUnit (f : padicComplexSeriesOneVar p) : Prop :=
  (∀ k, oneVarCoeff p k f ∈ completedMaxUnramified p ∧ ‖oneVarCoeff p k f‖ ≤ 1) ∧ ‖oneVarCoeff p 0 f‖ = 1

def cyclotomicSeriesAction (hp3 : 3 ≤ p) (σ : padicInertiaSubgroup p) (f : padicComplexSeriesOneVar p) : padicComplexSeriesOneVar p :=
  ((multFormalGroupFunctions p hp3).act σ (f : (rankOneBaseCp p).PS) : MvPowerSeries (Fin 1) ℂ_[p])

def oneVarInvariantDerivation (hp3 : 3 ≤ p) (f : padicComplexSeriesOneVar p) : padicComplexSeriesOneVar p :=
  ((multFormalGroupFunctions p hp3).ds (f : (rankOneBaseCp p).PS) : MvPowerSeries (Fin 1) ℂ_[p])

def logOneAddX (hp3 : 3 ≤ p) : padicComplexSeriesOneVar p :=
  ((multFormalGroupFunctions p hp3).sF : MvPowerSeries (Fin 1) ℂ_[p])

def logInvariantDerivation (hp3 : 3 ≤ p) (f : padicComplexSeriesOneVar p) : padicComplexSeriesOneVar p := logOneAddX p hp3 * oneVarInvariantDerivation p hp3 f

def isMulUnitCocycle (hp3 : 3 ≤ p) (H : Subgroup (padicInertiaSubgroup p)) (c : padicInertiaSubgroup p → padicComplexSeriesOneVar p) : Prop :=
  (∀ σ ∈ H, isIntegralSeriesUnit p (c σ)) ∧
  (∀ σ ∈ H, ∀ τ ∈ H, c (σ * τ) = c σ * cyclotomicSeriesAction p hp3 σ (c τ)) ∧
  ∀ k, Continuous fun σ : H => oneVarCoeff p k (c σ)

def senFunctionEquation (hp3 : 3 ≤ p) (H : Subgroup (padicInertiaSubgroup p)) (c : padicInertiaSubgroup p → padicComplexSeriesOneVar p)
    (A : padicComplexSeriesOneVar p) : Prop :=
  ∀ σ ∈ H, (cyclotomicSeriesAction p hp3 σ A - A) * c σ = logInvariantDerivation p hp3 (c σ)

def hasLogGrowthBound (hp3 : 3 ≤ p) (A : padicComplexSeriesOneVar p) : Prop :=
  ∃ (n1 : ℕ) (c : ℝ), (multFormalGroupData p hp3).n0 ≤ n1 ∧ ∀ n, n1 ≤ n →
    (rankOneBaseCp p).snorm ((multFormalGroupFunctions p hp3).jt n (A : (rankOneBaseCp p).PS)) ≤ (p : ℝ) ^ ((n : ℝ) + c)

def IntegerAtPPowerRootsOfUnity (A : padicComplexSeriesOneVar p) : Prop :=
  ∀ (n : ℕ) (ζ : ℂ_[p]), ζ ^ (p ^ n) = 1 → ∃ m : ℤ, oneVarSeriesEval p (ζ - 1) A = (m : ℂ_[p])

def isLogDerivForm (hp3 : 3 ≤ p) (A : padicComplexSeriesOneVar p) (x : ℂ_[p]) (F1 F2 : padicComplexSeriesOneVar p) : Prop :=
  A * F1 * F2 = logOneAddX p hp3 *
    (MvPowerSeries.C x * F1 * F2 - oneVarInvariantDerivation p hp3 F1 * F2 + F1 * oneVarInvariantDerivation p hp3 F2)

def senFunctionLogDerivForm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (H : Subgroup (padicInertiaSubgroup p)) (_ : IsOpen (H : Set (padicInertiaSubgroup p)))
    (c : padicInertiaSubgroup p → padicComplexSeriesOneVar p) (A : padicComplexSeriesOneVar p),
    isMulUnitCocycle p hp3 H c → A ∈ openUnitDiscFunctions p → senFunctionEquation p hp3 H c A → hasLogGrowthBound p hp3 A →
    IntegerAtPPowerRootsOfUnity p A →
    ∃ (x : ℂ_[p]) (F1 F2 : padicComplexSeriesOneVar p), F1 ∈ openUnitDiscFunctions p ∧ F2 ∈ openUnitDiscFunctions p ∧ F1 ≠ 0 ∧ F2 ≠ 0 ∧
      isLogDerivForm p hp3 A x F1 F2

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.MultiplicativeSenFunction

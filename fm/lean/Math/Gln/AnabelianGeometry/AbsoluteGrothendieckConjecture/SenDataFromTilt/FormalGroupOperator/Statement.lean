import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.StepStatements

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

def tiltRadiiCofinal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb),
    0 < ‖TD.eps 0 - 1‖ ∧ ‖TD.eps 0 - 1‖ < 1 ∧
    (∀ n : ℕ, ‖sharpRadiusElement p TD (TD.eps 0 - 1) n‖ = torsionPointRadius p n) ∧
    (∀ n : ℕ, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n ≤ torsionPointRadius p n) ∧
    (∀ n : ℕ, torsionPointRadius p n ∈ admissibleNormRadii ℂ_[p] p) ∧
    (∀ n m : ℕ, n ≤ m → torsionPointRadius p n ≤ torsionPointRadius p m) ∧
    ∀ r ∈ admissibleNormRadii ℂ_[p] p, ∃ n : ℕ, r ≤ torsionPointRadius p n

variable (p : ℕ) [Fact p.Prime]

def senOperatorConclusion (hp3 : 3 ≤ p) (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) : Prop :=
  ∃ (H : Subgroup (padicInertiaSubgroup p)) (T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS) (n1 : ℕ) (c : ℝ),
    IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) ∧
    (∀ σ ∈ H, senCocycleMatrixCp p U σ * T.map ((multFormalGroupFunctions p hp3).act σ) =
      (senCocycleMatrixCp p U σ).map (fun f => (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds f) + T * senCocycleMatrixCp p U σ) ∧
    (multFormalGroupData p hp3).n0 ≤ n1 ∧
    (∀ n, n1 ≤ n → ∀ i j, (rankOneBaseCp p).snorm ((multFormalGroupFunctions p hp3).jt n (T i j)) ≤ (p : ℝ) ^ ((n : ℝ) + c)) ∧
    ∀ n : ℕ, isSenOperatorAtRadius₂ p hp3 (torsionPointRadius p n) H U T

def senOperatorIngredients : Prop :=
  tiltRadiiCofinal ∧ tiltUntiltCocyclesContinuous ∧ senOperatorSeriesForm ∧ pinnedOperatorUnique ∧ pinnedOperatorCommutes ∧
    gaussNormMono ∧ jetNormBound

def senOperatorOfTiltDerivative : Prop :=
  senOperatorIngredients →
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb),
    TiltCongruentCocyclesDerivatives p TD →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)),
      isSenGaloisData p R H0 U → senOperatorConclusion p hp3 R H0 U

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

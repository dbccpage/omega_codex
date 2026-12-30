import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.StepStatements

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

def cocycleTiltPowCongrModP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb)
    (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (vb : Cb), isSenGaloisData p R H0 U → 0 < ‖vb‖ → ‖vb‖ < 1 →
    ∀ n, ∀ σ ∈ H0, ∀ i j, ‖untiltCocycle p TD U vb n σ i j -
      TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (tiltCocycle p U vb σ i j))‖ ≤ (p : ℝ)⁻¹

def cocyclesTendToOneSupNorm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb)
    (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (vb : Cb), 0 < R → isSenGaloisData p R H0 U → 0 < ‖vb‖ → ‖vb‖ < 1 →
    Tendsto (fun σ => matrixSupNorm (tiltCocycle p U vb σ - infiniteIdentityMatrix)) (𝓝[(H0 : Set (baseGaloisGroup p))] 1) (𝓝 0) ∧
    ∀ n, Tendsto (fun σ => matrixSupNorm (untiltCocycle p TD U vb n σ - infiniteIdentityMatrix))
      (𝓝[(H0 : Set (baseGaloisGroup p))] 1) (𝓝 0)

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

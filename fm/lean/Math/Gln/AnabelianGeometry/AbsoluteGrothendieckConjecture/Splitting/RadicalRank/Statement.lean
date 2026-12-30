import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Statements

namespace AbsoluteGrothendieck.WeightTowerSplitting.R
open AbsoluteGrothendieck.WeightTowerSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def varyingFactorKoszulLemma : Prop := ∀ (d σ a n1 : ℕ) (c : ℝ) (M : Matrix (Fin d) (Fin d) (padicComplexPowerSeries p d)) (G : padicComplexPowerSeries p d),
    σ < d → evA p 1 G ≠ 0 →
    (∀ n, n1 ≤ n → (G ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ : Fin d => torsionPointRadius p n) G ≤ (p : ℝ) ^ c) ∧ ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ : Fin d => torsionPointRadius p n) (M i j) ≤ (p : ℝ) ^ ((a : ℝ) * n + c)) →
    (∀ n, n1 ≤ n → ∀ ζ ∈ Lev p d n, (fun i => ζ i - 1) ᵥ* M.map (evA p ζ) = evA p ζ G • (fun i => ζ i - 1) ∧
      (M.map (evA p ζ)).rank ≤ σ) →
    d ≤ (a + 1) * σ

def RadicalRankSecondStep : Prop := ∀ (A : ChainFormData p) (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))
    (N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]) (T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)) (s : ℤ → ℕ),
    A.Gal act U N T s → A.Plus act →
    ∃ (M : Matrix (Fin A.h) (Fin A.h) (padicComplexPowerSeries p A.h)) (G : padicComplexPowerSeries p A.h) (a n1 : ℕ) (c : ℝ),
      a + 1 ≤ Set.ncard {k | s k ≠ 0} + 2 ∧ evA p 1 G ≠ 0 ∧
      (∀ n, n1 ≤ n → (G ∈ tateAlgebraEqualRadius ℂ_[p] A.h (torsionPointRadius p n) ∧
        polyradiusGaussNorm (fun _ : Fin A.h => torsionPointRadius p n) G ≤ (p : ℝ) ^ c) ∧ ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] A.h (torsionPointRadius p n) ∧
        polyradiusGaussNorm (fun _ : Fin A.h => torsionPointRadius p n) (M i j) ≤ (p : ℝ) ^ ((a : ℝ) * n + c)) ∧
      ∀ n, n1 ≤ n → ∀ ζ ∈ Lev p A.h n,
        (fun i => ζ i - 1) ᵥ* M.map (evA p ζ) = evA p ζ G • (fun i => ζ i - 1) ∧
        (M.map (evA p ζ)).rank ≤ 1 + A.kg - A.kz 1

end
end AbsoluteGrothendieck.WeightTowerSplitting.R

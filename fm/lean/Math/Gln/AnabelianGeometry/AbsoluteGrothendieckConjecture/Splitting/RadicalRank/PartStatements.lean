import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.Statement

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

def SenOperatorPreservesCycles : Prop := ∀ (A : ChainFormData p) (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))
    (N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]) (T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)) (s : ℤ → ℕ),
    A.Gal act U N T s → Pt_Cut p → ∀ ζ, Tor p ζ → A.dz ζ ᵥ* T.map (evA p ζ) = 0

def WeightZeroCycleOrthogonality : Prop := ∀ (A : ChainFormData p) (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))
    (N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]) (T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)) (s : ℤ → ℕ),
    A.Gal act U N T s → Pt_Cut p → ∀ ζ, Tor p ζ → ∀ (m : ℕ) (a : Fin m → Fin A.R → ℂ_[p]) (k : Fin m → ℤ),
    (∀ i, A.EigR act U ζ (k i) (a i)) → (∀ (c : Fin m → ℂ_[p]) (e : ℂ_[p]), ∑ i, c i • a i = e • A.dz ζ → c = 0) →
    (∀ x, x ⬝ᵥ A.ρz ζ = 0 → ∃ (c : Fin m → ℂ_[p]) (e : ℂ_[p]), x = ∑ i, c i • a i + e • A.dz ζ) →
    ∀ y, A.dz ζ ⬝ᵥ y = 0 → (∀ i, k i ≠ 0 → a i ⬝ᵥ y = 0) → ∀ w ∈ A.SpanOfValuesAt ζ⁻¹, A.bz ζ y w = 0

def PointGramRankLeGenericRank : Prop := ∀ (A : ChainFormData p), A.Ok → ∀ (q : ℕ) (m : Fin q → A.P), (∀ j, m j ∈ A.J) → ∀ ζ, Tor p ζ →
    (Matrix.of fun j j' => ev p ζ (A.b (m j) (m j'))).rank ≤ A.kg

def SenOperatorGaussNormBound : Prop := ∀ (h R : ℕ) (act : OpenInertiaAction p h) (N : Matrix (Fin h) (Fin h) ℂ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)),
    OpenSubgroupModule.Sen p act N U T → ∀ (L : Matrix (Fin h) (Fin R) (padicIntMvPowerSeries p h)) (E : Matrix (Fin R) (Fin h) (padicIntMvPowerSeries p h))
    (f : Polynomial ℤ), ∃ (n1 : ℕ) (c : ℝ), ∀ n, n1 ≤ n → ∀ i j,
      (L.map (zA p) * Polynomial.aeval T f * E.map (zA p)) i j ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p n) ((L.map (zA p) * Polynomial.aeval T f * E.map (zA p)) i j) ≤
        (p : ℝ) ^ ((f.natDegree : ℝ) * n + c)

end
end AbsoluteGrothendieck.WeightTowerSplitting.R

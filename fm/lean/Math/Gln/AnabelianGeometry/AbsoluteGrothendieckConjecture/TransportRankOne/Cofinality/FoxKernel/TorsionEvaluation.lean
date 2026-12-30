import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.CoefficientFiltration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.TorsionPointValues

namespace AbsoluteGrothendieck.TransportRankOne.Cof
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

theorem iA_map_mul {h : ℕ} (f g : padicIntMvPowerSeries p h) : iA p (f * g) = iA p f * iA p g :=
  map_mul (MvPowerSeries.map (rankOneBaseCp p).ι) f g

theorem iA_map_add {h : ℕ} (f g : padicIntMvPowerSeries p h) : iA p (f + g) = iA p f + iA p g :=
  map_add (MvPowerSeries.map (rankOneBaseCp p).ι) f g

theorem iA_map_sum {h : ℕ} {ι : Type} (t : Finset ι) (f : ι → padicIntMvPowerSeries p h) : iA p (∑ i ∈ t, f i) = ∑ i ∈ t, iA p (f i) :=
  map_sum (MvPowerSeries.map (rankOneBaseCp p).ι) f t

section
variable (hS : TorsionTranslationRingHom p) {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ)
include hS hζ

theorem evZ_iA_mul (f g : padicIntMvPowerSeries p h) : evZ p ζ (iA p (f * g)) = evZ p ζ (iA p f) * evZ p ζ (iA p g) := by
  rw [iA_map_mul]; exact AbsoluteGrothendieck.TransportRankOne.Fl.evZ_mul hS hζ ((hS h).1 f) ((hS h).1 g)

theorem evZ_iA_add (f g : padicIntMvPowerSeries p h) : evZ p ζ (iA p (f + g)) = evZ p ζ (iA p f) + evZ p ζ (iA p g) := by
  rw [iA_map_add]; exact AbsoluteGrothendieck.TransportRankOne.Fl.evZ_add hS hζ ((hS h).1 f) ((hS h).1 g)

theorem evZ_iA_sum {ι : Type} (t : Finset ι) (f : ι → padicIntMvPowerSeries p h) :
    evZ p ζ (iA p (∑ i ∈ t, f i)) = ∑ i ∈ t, evZ p ζ (iA p (f i)) := by
  rw [iA_map_sum]; exact AbsoluteGrothendieck.TransportRankOne.Fl.evZ_sum hS hζ t fun i => (hS h).1 (f i)
end

theorem evZ_iA_th_eq_one_of_toZModPow_eq_zero {h n : ℕ} {ζ : Fin h → ℂ_[p]} (hn : ∀ i, ζ i ^ p ^ n = 1) (a : Fin h → ℤ_[p])
    (ha : ∀ i, PadicInt.toZModPow n (a i) = 0) : evZ p ζ (iA p (th p a)) = 1 := by
  rw [evZ_iA_eq_ev]
  have e := ((AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupRingEvaluationRules_holds (p := p) h).2.2 n ζ hn).2.1 a
  show AbsoluteGrothendieck.DeterminantFactorization.ev p ζ (AbsoluteGrothendieck.DeterminantFactorization.grp p a) = 1
  rw [e]
  simp [ha]

end AbsoluteGrothendieck.TransportRankOne.Cof

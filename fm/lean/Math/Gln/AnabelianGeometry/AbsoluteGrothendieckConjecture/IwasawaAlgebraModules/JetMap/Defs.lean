import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules
namespace AbsoluteGrothendieck.IwasawaAlgebraModules.JetMap₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.IwasawaAlgebraModules
  MvPowerSeries Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def coordinateJet {h R m : ℕ} (k : ℕ) (z : Fin h → ℂ_[p]) (s : Fin m → padicIntMvPowerSeries p h)
    (y : Fin R × Fin m → ℂ_[p]) : Fin R → (Fin h →₀ ℕ) → ℂ_[p] :=
  ∑ q, y q • padicSeriesVecJet p k z (Pi.single q.1 (s q.2))

theorem coordinateJet_add {h R m : ℕ} (k : ℕ) (z : Fin h → ℂ_[p]) (s : Fin m → padicIntMvPowerSeries p h)
    (y y' : Fin R × Fin m → ℂ_[p]) : coordinateJet p k z s (y + y') = coordinateJet p k z s y + coordinateJet p k z s y' := by
  simp only [coordinateJet, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem coordinateJet_smul {h R m : ℕ} (k : ℕ) (z : Fin h → ℂ_[p]) (s : Fin m → padicIntMvPowerSeries p h)
    (a : ℂ_[p]) (y : Fin R × Fin m → ℂ_[p]) : coordinateJet p k z s (a • y) = a • coordinateJet p k z s y := by
  simp only [coordinateJet, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

def coordinateJetLinearMap {h R m : ℕ} (k : ℕ) (z : Fin h → ℂ_[p]) (s : Fin m → padicIntMvPowerSeries p h) :
    (Fin R × Fin m → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → (Fin h →₀ ℕ) → ℂ_[p]) where
  toFun := coordinateJet p k z s
  map_add' := coordinateJet_add p k z s
  map_smul' := coordinateJet_smul p k z s

theorem end_p_ne (E : ℕ) : padicIntToComplexPadic p ((p : ℤ_[p]) ^ E) ≠ 0 := by
  show (rankOneBaseCp p).ι _ ≠ 0
  rw [map_pow, map_natCast]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
end
end AbsoluteGrothendieck.IwasawaAlgebraModules.JetMap₂

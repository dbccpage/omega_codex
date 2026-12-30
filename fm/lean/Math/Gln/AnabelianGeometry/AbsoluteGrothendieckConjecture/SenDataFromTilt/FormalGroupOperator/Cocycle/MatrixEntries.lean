import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ClosedDiscs.Estimates

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

def binomialSeriesSubOne (a : ℤ_[p]) : MvPowerSeries (Fin 1) ℤ_[p] := padicBinomialSeries₂ (RingHom.id ℤ_[p]) a - 1

def cocycleMatrixPadicCoeff (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : padicInertiaSubgroup p) (i j : Fin R)
    (l k : ℕ) : ℤ_[p] :=
  coeff (Finsupp.single (0 : Fin 1) l) (U σ i j * binomialSeriesSubOne (cyclotomicCharValue p σ) ^ k)

theorem cc_bin_map {K : Type} [CommRing K] (ι : ℤ_[p] →+* K) (a : ℤ_[p]) :
    padicBinomialSeries₂ ι a - 1 = MvPowerSeries.map ι (binomialSeriesSubOne a) := by
  unfold binomialSeriesSubOne
  rw [map_sub, map_one]
  congr 1

theorem cocycleMatrix_entry_eq {K : Type} [Field K] (ι : ℤ_[p] →+* K)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : padicInertiaSubgroup p) (v sv : K)
    (a b : Fin R × ℕ) :
    substitutionMatrix₂ v sv ((U σ).map (MvPowerSeries.map ι)) (padicBinomialSeries₂ ι (cyclotomicCharValue p σ) - 1) a b =
      v ^ a.2 * (sv ^ b.2)⁻¹ * ι (cocycleMatrixPadicCoeff U σ a.1 b.1 a.2 b.2) := by
  unfold substitutionMatrix₂ cocycleMatrixPadicCoeff
  rw [cc_bin_map, Matrix.map_apply, mul_comm (MvPowerSeries.map ι (U σ a.1 b.1)), mul_assoc,
    ← map_pow, ← map_mul, coeff_C_mul, coeff_map, mul_assoc]

theorem binomialSeriesSubOne_const (a : ℤ_[p]) : constantCoeff (binomialSeriesSubOne a) = 0 := by
  unfold binomialSeriesSubOne
  rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_padicBinomialSeries]
  simp

theorem cocycleMatrixPadicCoeff_lt (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : padicInertiaSubgroup p)
    (i j : Fin R) {l k : ℕ} (h : l < k) : cocycleMatrixPadicCoeff U σ i j l k = 0 := by
  unfold cocycleMatrixPadicCoeff
  obtain ⟨Q, hQ⟩ : (X 0 : MvPowerSeries (Fin 1) ℤ_[p]) ∣ binomialSeriesSubOne (cyclotomicCharValue p σ) := by
    rw [X_dvd_iff]
    intro m hm
    have : m = 0 := Finsupp.ext fun t => by
      fin_cases t
      exact hm
    rw [this, coeff_zero_eq_constantCoeff_apply, binomialSeriesSubOne_const]
  rw [hQ, mul_pow, mul_left_comm]
  refine X_pow_dvd_iff.mp (dvd_mul_right _ _) _ ?_
  simpa using h

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointRadius
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointEvaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.GaussNormTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.DerivationEvaluation

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem map_sortedMinor {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') {R : ℕ} (m : ℕ)
    (B : Matrix (Fin R) (Fin R) S) (I J : Finset (Fin R)) :
    f (sortedMinor m B I J) = sortedMinor m (B.map f) I J := by
  unfold sortedMinor
  split_ifs with hIJ
  · rw [RingHom.map_det]
    rfl
  · exact map_zero f

theorem directionalDerivation_leibniz {h : ℕ} (y : Fin h → ℂ_[p]) (f g : MvPowerSeries (Fin h) ℂ_[p]) :
    directionalDerivation p y (f * g) = f * directionalDerivation p y g + g * directionalDerivation p y f := by
  unfold directionalDerivation invariantDerivationPadicComplex
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm, ← smul_add]
  congr 1
  ring

theorem directionalDerivation_add₂ {h : ℕ} (y : Fin h → ℂ_[p]) (f g : MvPowerSeries (Fin h) ℂ_[p]) :
    directionalDerivation p y (f + g) = directionalDerivation p y f + directionalDerivation p y g := by
  unfold directionalDerivation invariantDerivationPadicComplex
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, mul_add, smul_add]

theorem directionalDerivation_one {h : ℕ} (y : Fin h → ℂ_[p]) : directionalDerivation p y 1 = 0 := by
  unfold directionalDerivation invariantDerivationPadicComplex
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Derivation.map_one_eq_zero, mul_zero, smul_zero]

theorem directionalDerivation_zero₂ {h : ℕ} (y : Fin h → ℂ_[p]) : directionalDerivation p y 0 = 0 := by
  unfold directionalDerivation invariantDerivationPadicComplex
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_zero, mul_zero, smul_zero]

theorem directionalDerivation_mem_tateAlgebra₂ {h : ℕ} {r : ℝ} (hr : 0 < r) (y : Fin h → ℂ_[p])
    {f : MvPowerSeries (Fin h) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    directionalDerivation p y f ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  unfold directionalDerivation invariantDerivationPadicComplex
  refine Subring.sum_mem _ fun i _ => ?_
  rw [MvPowerSeries.smul_eq_C_mul]
  refine (tateAlgebraEqualRadius ℂ_[p] h r).mul_mem (MvPowerSeries.isRestricted_C _ _) ?_
  exact (tateAlgebraEqualRadius ℂ_[p] h r).mul_mem
    ((tateAlgebraEqualRadius ℂ_[p] h r).add_mem (tateAlgebraEqualRadius ℂ_[p] h r).one_mem (tate_X p r i))
    (tate_d p hr i hf)

def dualNumberEvalHom {h : ℕ} {z : Fin h → ℂ_[p]} {r : ℝ} (hr : 0 < r) (hz : ∀ k, ‖z k‖ ≤ r)
    (y : Fin h → ℂ_[p]) : tateAlgebraEqualRadius ℂ_[p] h r →+* DualNumber ℂ_[p] where
  toFun f := TrivSqZeroExt.inl (evalCpPowerSeries p z f) +
    TrivSqZeroExt.inr (evalCpPowerSeries p z (directionalDerivation p y f))
  map_one' := by
    ext
    · simp [evalCpPowerSeries_one]
    · simp [directionalDerivation_one, evalCpPowerSeries_zero]
  map_mul' f g := by
    have hDf := directionalDerivation_mem_tateAlgebra₂ p hr y f.2
    have hDg := directionalDerivation_mem_tateAlgebra₂ p hr y g.2
    ext
    · simp [evalCpPowerSeries_mul p hz f.2 g.2]
    · simp only [Subring.coe_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add, directionalDerivation_leibniz]
      rw [evalCpPowerSeries_add p hz ((tateAlgebraEqualRadius ℂ_[p] h r).mul_mem f.2 hDg)
          ((tateAlgebraEqualRadius ℂ_[p] h r).mul_mem g.2 hDf),
        evalCpPowerSeries_mul p hz f.2 hDg, evalCpPowerSeries_mul p hz g.2 hDf, smul_eq_mul, op_smul_eq_mul]
      ring
  map_zero' := by
    ext
    · simp [evalCpPowerSeries_zero]
    · simp [directionalDerivation_zero₂, evalCpPowerSeries_zero]
  map_add' f g := by
    have hDf := directionalDerivation_mem_tateAlgebra₂ p hr y f.2
    have hDg := directionalDerivation_mem_tateAlgebra₂ p hr y g.2
    ext
    · simp [evalCpPowerSeries_add p hz f.2 g.2]
    · simp [directionalDerivation_add₂, evalCpPowerSeries_add p hz hDf hDg]

theorem evalCommutesWithMinors_holds : evalCommutesWithMinors p := by
  intro h R m k F hF z hz y I J
  have hr : 0 < torsionPointRadius p k := torsionRadius_pos (p := p) k
  have hzr : ∀ l, ‖z l‖ ≤ torsionPointRadius p k := fun l => torsion_norm_le_levelRadius_of_one_add_pow_eq_one p k (z l) (hz l)
  let Fs : Matrix (Fin R) (Fin R) (tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) := fun i j => ⟨F i j, hF i j⟩
  have hmin : sortedMinor m F I J =
      ((sortedMinor m Fs I J : tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) : MvPowerSeries (Fin h) ℂ_[p]) :=
    (map_sortedMinor (tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)).subtype m Fs I J).symm
  have hE : Fs.map (tateAlgebraEvalHom p hzr) = seriesMatrixEval p z F := by
    ext i j
    rfl
  have hE2 : Fs.map (dualNumberEvalHom p hr hzr y) =
      dualNumberMatrix (seriesMatrixEval p z F) (seriesMatrixEval p z (directionalDerivationMatrix p y F)) := by
    ext i j
    · rw [Matrix.map_apply]
      simp [dualNumberEvalHom, dualNumberMatrix, seriesMatrixEval, Fs]
    · rw [Matrix.map_apply]
      simp [dualNumberEvalHom, dualNumberMatrix, seriesMatrixEval, directionalDerivationMatrix, Fs]
  rw [hmin]
  constructor
  · have h3 := map_sortedMinor (tateAlgebraEvalHom p hzr) m Fs I J
    rw [hE] at h3
    exact h3
  · have h3 := map_sortedMinor (dualNumberEvalHom p hr hzr y) m Fs I J
    rw [hE2] at h3
    unfold minorEpsCoeff
    rw [← h3]
    simp [dualNumberEvalHom]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.Evaluation

noncomputable section

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

theorem norm_lt_one_of_isTorsionPointOfLevel {h n : ℕ} {z : Fin h → ℂ_[p]} (hz : isTorsionPointOfLevel p n z) :
    ∀ i, ‖z i‖ < 1 :=
  sub_root_norm n z hz

def torsionPointEvalRingHom {h n : ℕ} (z : Fin h → ℂ_[p]) (hz : isTorsionPointOfLevel p n z) : padicIntMvPowerSeries p h →+* ℂ_[p] :=
  polydiscEvalRingHom z (norm_lt_one_of_isTorsionPointOfLevel hz)

theorem torsionPointEvalRingHom_apply {h n : ℕ} {z : Fin h → ℂ_[p]} (hz : isTorsionPointOfLevel p n z) (f : padicIntMvPowerSeries p h) :
    torsionPointEvalRingHom z hz f = padicSeriesTaylorCoeff p z f 0 :=
  polydiscEvalRingHom_apply _ _ f

theorem binomialPower_natCast_eq_pow {h : ℕ} (j : Fin h) (k : ℕ) : onePlusXPadicPow p j (k : ℤ_[p]) = (1 + X j) ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero, padicBinomialPow_zero, pow_zero]
  | succ k ih => rw [Nat.cast_succ, padicBinomialPow_add, ih, padicBinomialPow_one, pow_succ]

theorem pow_dvd_sub_toZModPow_val (n : ℕ) (c : ℤ_[p]) :
    (p : ℤ_[p]) ^ n ∣ c - (((PadicInt.toZModPow n c).val : ℕ) : ℤ_[p]) := by
  have hk : c - (((PadicInt.toZModPow n c).val : ℕ) : ℤ_[p]) ∈
      RingHom.ker (PadicInt.toZModPow (p := p) n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hk
  exact hk

theorem torsionPointEvalRingHom_X {h n : ℕ} {z : Fin h → ℂ_[p]} (hz : isTorsionPointOfLevel p n z) (j : Fin h) :
    torsionPointEvalRingHom z hz (1 + X j) = 1 + z j := by
  rw [← padicBinomialPow_one, torsionPointEvalRingHom_apply]
  exact eval_binomialSeries_one z j

theorem torsionEvalRingHom_binomialPower {h n : ℕ} {z : Fin h → ℂ_[p]} (hz : isTorsionPointOfLevel p n z) (j : Fin h)
    (c : ℤ_[p]) : torsionPointEvalRingHom z hz (onePlusXPadicPow p j c) = (1 + z j) ^ (PadicInt.toZModPow n c).val := by
  have e1 : onePlusXPadicPow p j c = onePlusXPadicPow p j (((PadicInt.toZModPow n c).val : ℕ) : ℤ_[p]) *
      onePlusXPadicPow p j (c - (((PadicInt.toZModPow n c).val : ℕ) : ℤ_[p])) := by
    rw [← padicBinomialPow_add]
    congr 1
    ring
  have e2 : torsionPointEvalRingHom z hz (onePlusXPadicPow p j (c - (((PadicInt.toZModPow n c).val : ℕ) : ℤ_[p]))) = 1 := by
    rw [torsionPointEvalRingHom_apply]
    exact eval_binomialSeries_eq_one_of_rootOfUnity n z j (hz j) _ (pow_dvd_sub_toZModPow_val n c)
  rw [e1, map_mul, e2, mul_one, binomialPower_natCast_eq_pow, map_pow, torsionPointEvalRingHom_X]

def matrixTorsionPoint {h : ℕ} (n : ℕ) (A : Matrix (Fin h) (Fin h) ℤ_[p]) (z : Fin h → ℂ_[p]) :
    Fin h → ℂ_[p] :=
  fun i => (∏ j, (1 + z j) ^ (PadicInt.toZModPow n (A i j)).val) - 1

theorem tors_st {h n : ℕ} (A : Matrix (Fin h) (Fin h) ℤ_[p]) {z : Fin h → ℂ_[p]}
    (hz : isTorsionPointOfLevel p n z) : isTorsionPointOfLevel p n (matrixTorsionPoint n A z) := by
  intro i
  unfold matrixTorsionPoint
  rw [add_sub_cancel, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← pow_mul, mul_comm, pow_mul, hz j, one_pow]

theorem eval_galoisSubst_X_eq_matrixTorsionPoint {h n : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p)
    {z : Fin h → ℂ_[p]} (hz : isTorsionPointOfLevel p n z) (i : Fin h) :
    padicSeriesTaylorCoeff p z (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst p a σ (X i)) 0 = matrixTorsionPoint n (a σ) z i := by
  rw [← torsionPointEvalRingHom_apply hz]
  unfold AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst
  rw [subst_X (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries_hasSubst a σ)]
  unfold AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries matrixTorsionPoint
  rw [map_sub, map_prod, map_one]
  simp only [torsionEvalRingHom_binomialPower hz]

theorem eval_galoisSubst_torsionPoint {h n : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (σ : padicInertiaSubgroup p) {z : Fin h → ℂ_[p]} (hz : isTorsionPointOfLevel p n z) (f : padicIntMvPowerSeries p h) :
    padicSeriesTaylorCoeff p z (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst p a σ f) 0 = padicSeriesTaylorCoeff p (matrixTorsionPoint n (a σ) z) f 0 := by
  have hw : (fun i => padicSeriesTaylorCoeff p z (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst p a σ (X i)) 0) = matrixTorsionPoint n (a σ) z :=
    funext (eval_galoisSubst_X_eq_matrixTorsionPoint a σ hz)
  rw [eval_galoisSubst_eq_eval_comp a σ z (norm_lt_one_of_isTorsionPointOfLevel hz) (fun i => by
    rw [eval_galoisSubst_X_eq_matrixTorsionPoint a σ hz]
    exact norm_lt_one_of_isTorsionPointOfLevel (tors_st (a σ) hz) i) f, hw]

theorem ev_sub_tors {h n : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) {z : Fin h → ℂ_[p]} (hz : isTorsionPointOfLevel p n z) (f : padicIntMvPowerSeries p h) :
    padicSeriesTaylorCoeff p z (latticeActionSubst p act σ f) 0 =
      padicSeriesTaylorCoeff p (matrixTorsionPoint n (Matrix.of (latticeActionMatrixEntry p act σ)) z) f 0 :=
  eval_galoisSubst_torsionPoint (fun τ => Matrix.of (latticeActionMatrixEntry p act τ)) σ hz f

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

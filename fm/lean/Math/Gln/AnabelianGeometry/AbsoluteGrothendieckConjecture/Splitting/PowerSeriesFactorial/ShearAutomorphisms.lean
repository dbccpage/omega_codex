import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.GroupElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.SubstitutionLinearTerms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.PrimeP

namespace AbsoluteGrothendieck.WeightTowerSplitting.Fact
open MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def shearNilpotentMatrix (p : ℕ) [Fact p.Prime] (h N : ℕ) : Matrix (Fin (h + 1)) (Fin (h + 1)) ℤ_[p] :=
  fun i j => if j = 0 ∧ i ≠ 0 then (p : ℤ_[p]) ^ (N * i.val) else 0

theorem shearNilpotentMatrix_mul_self (h N : ℕ) : shearNilpotentMatrix p h N * shearNilpotentMatrix p h N = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [shearNilpotentMatrix]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

theorem M_inv1 (h N : ℕ) : (1 - shearNilpotentMatrix p h N) * (1 + shearNilpotentMatrix p h N) = 1 := by
  rw [sub_mul, one_mul, mul_add, mul_one, shearNilpotentMatrix_mul_self]; abel

theorem M_inv2 (h N : ℕ) : (1 + shearNilpotentMatrix p h N) * (1 - shearNilpotentMatrix p h N) = 1 := by
  rw [add_mul, one_mul, mul_sub, mul_one, shearNilpotentMatrix_mul_self]; abel

noncomputable def shearMatrix₂ (p : ℕ) [Fact p.Prime] (h N : ℕ) : Matrix (Fin (h + 1)) (Fin (h + 1)) ℤ_[p] :=
  1 + shearNilpotentMatrix p h N

noncomputable def shearMatrixInv (p : ℕ) [Fact p.Prime] (h N : ℕ) : Matrix (Fin (h + 1)) (Fin (h + 1)) ℤ_[p] :=
  1 - shearNilpotentMatrix p h N

noncomputable def pushRingHom {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) : padicIntMvPowerSeries p j →+* padicIntMvPowerSeries p h :=
  (Classical.choose ((AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.substitution_rules_holds (p := p)).2 j h y).1).toRingHom

theorem pushRingHom_apply {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (f : padicIntMvPowerSeries p j) :
    pushRingHom y f = push p y f :=
  Classical.choose_spec ((AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.substitution_rules_holds (p := p)).2 j h y).1 f

theorem push_push_of_mul_eq_one {h : ℕ} (y y' : Matrix (Fin h) (Fin h) ℤ_[p]) (hy : y' * y = 1) (f : padicIntMvPowerSeries p h) :
    push p y (push p y' f) = f := by
  rw [((AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.substitution_rules_holds (p := p)).2 h h y).2.2.1 h y' f, hy, (AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.substitution_rules_holds (p := p)).1]

noncomputable def shearAutomorphism (h N : ℕ) : padicIntMvPowerSeries p (h + 1) ≃+* padicIntMvPowerSeries p (h + 1) :=
  RingEquiv.ofRingHom (pushRingHom (shearMatrix₂ p h N)) (pushRingHom (shearMatrixInv p h N))
    (by ext1 f; simp only [RingHom.comp_apply, pushRingHom_apply, RingHom.id_apply]; exact push_push_of_mul_eq_one _ _ (M_inv1 (p := p) h N) f)
    (by ext1 f; simp only [RingHom.comp_apply, pushRingHom_apply, RingHom.id_apply]; exact push_push_of_mul_eq_one _ _ (M_inv2 (p := p) h N) f)

theorem shearAutomorphism_apply (h N : ℕ) (f : padicIntMvPowerSeries p (h + 1)) : shearAutomorphism h N f = push p (shearMatrix₂ p h N) f :=
  pushRingHom_apply _ f

theorem grp_nsmul {h : ℕ} (z : Fin h → ℤ_[p]) (k : ℕ) : grp p (k • z) = grp p z ^ k := by
  induction k with
  | zero => simp [((AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupElementLinearTermRules_holds (p := p)) h).1]
  | succ k ih => rw [succ_nsmul, ((AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupElementLinearTermRules_holds (p := p)) h).2.1, ih, pow_succ]

theorem grp_row {h : ℕ} (N : ℕ) (i : Fin (h + 1)) :
    grp p (shearMatrix₂ p h N i) = (1 + X i) * (if i = 0 then 1 else (1 + X 0) ^ (p ^ (N * i.val))) := by
  have hGR := (AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupElementLinearTermRules_holds (p := p)) (h + 1)
  have hrow : shearMatrix₂ p h N i = Pi.single i 1 + shearNilpotentMatrix p h N i := by
    ext j; simp [shearMatrix₂, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hrow, hGR.2.1, hGR.2.2.2.1]
  congr 1
  by_cases hi : i = 0
  · rw [if_pos hi]
    have : shearNilpotentMatrix p h N i = 0 := by ext j; simp [shearNilpotentMatrix, hi]
    rw [this, hGR.1]
  · rw [if_neg hi]
    have : shearNilpotentMatrix p h N i = (p ^ (N * i.val) : ℕ) • Pi.single (0 : Fin (h + 1)) (1 : ℤ_[p]) := by
      ext j; by_cases hj : j = 0
      · subst hj; simp [shearNilpotentMatrix, hi]
      · simp [shearNilpotentMatrix, hj]
    rw [this, grp_nsmul, hGR.2.2.2.1]

end AbsoluteGrothendieck.WeightTowerSplitting.Fact

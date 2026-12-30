import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.ActionDerivative.ExponentDerivative

namespace AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative

open MvPowerSeries Finsupp Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
variable {p : ℕ} [Fact p.Prime]

theorem hasCoeffwiseDerivAtOne_subst (ι : ℤ_[p] →+* K) (f : MvPowerSeries (Fin 1) K) :
    hasCoeffwiseDerivAtOne (fun x : K => subst (fun _ : Fin 1 => binomialSeriesFinOne x - 1) f)
      (binomialSeriesExponentDeriv * pderiv (R := K) 0 f) := by
  intro I
  obtain ⟨n, rfl⟩ : ∃ n, I = single 0 n := ⟨I 0, finOne_eq_single I⟩
  have e : (fun x : K => coeff (single 0 n) (subst (fun _ : Fin 1 => binomialSeriesFinOne x - 1) f)) =
      fun x => ∑ j ∈ Finset.range (n + 1),
        coeff (single 0 j) f * coeff (single 0 n) ((binomialSeriesFinOne x - 1) ^ j) :=
    funext fun x => coeff_single_subst_eq_sum_range (Bm1_const x) f n
  rw [e, ← sum_pderiv]
  exact HasDerivAt.fun_sum fun j _ => (hasCoeffwiseDerivAtOne_pow ι j (single 0 n)).const_mul _

theorem C_mul_binomialPolynomial_succ (n : ℕ) :
    Polynomial.C ((n : K) + 1) * binomialPolynomial K (n + 1) =
      binomialPolynomial K n * (Polynomial.X - Polynomial.C (n : K)) := by
  apply Polynomial.funext
  intro x
  have hn : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : ((n.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [binomialPolynomial, Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_succ_right,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  field_simp

theorem one_add_X_mul_pderiv_eq (ι : ℤ_[p] →+* K) :
    (1 + X 0) * pderiv (R := K) 0 (binomialSeriesExponentDeriv (K := K)) = binomialSeriesExponentDeriv + (1 + X 0) := by
  refine finOne_ext_coeff_single fun n => ?_
  rw [coeff_one_add_X_mul_pderiv₂, map_add, ← binomialSeriesFinOne_one ι, binomialSeriesFinOne_coeff, binomialSeriesExponentDeriv_coeff,
    binomialSeriesExponentDeriv_coeff]
  have hd := congrArg (fun q => (Polynomial.derivative q).eval (1 : K)) (C_mul_binomialPolynomial_succ n)
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X,
    zero_mul, zero_add, sub_zero, mul_one] at hd
  linear_combination hd

theorem one_add_X_mul_log_ode :
    (1 + X 0) * pderiv (R := K) 0 ((1 + X 0) * mulFormalLog (Cp := K)) =
      (1 + X 0) * mulFormalLog (Cp := K) + (1 + X 0) := by
  have h := mulInvariantDerivation_log (Cp := K)
  rw [mulInvariantDerivation_apply] at h
  rw [Derivation.leibniz, map_add, pderiv_one, pderiv_X_self, smul_eq_mul, smul_eq_mul,
    zero_add]
  linear_combination (1 + X 0) * h

theorem binomialSeriesExponentDeriv_eq (ι : ℤ_[p] →+* K) : binomialSeriesExponentDeriv (K := K) = (1 + X 0) * mulFormalLog := by
  have h := eq_of_one_add_X_mul_pderiv_eq_of_constantCoeff_eq (1 : K) (binomialSeriesExponentDeriv - (1 + X 0) * mulFormalLog) 0 ?_ ?_ ?_
  · exact sub_eq_zero.mp h
  · rw [map_sub, map_mul, mulFormalLog_const, mul_zero, sub_zero, map_zero,
      ← coeff_zero_eq_constantCoeff_apply, ← single_zero (0 : Fin 1), binomialSeriesExponentDeriv_const]
  · rw [map_sub, mul_sub, one_add_X_mul_pderiv_eq ι, one_add_X_mul_log_ode, map_one, one_mul]
    ring
  · simp

theorem subst_X_fin_one_eq_self {R : Type} [CommRing R] (f : MvPowerSeries (Fin 1) R) :
    subst (fun _ : Fin 1 => (X 0 : MvPowerSeries (Fin 1) R)) f = f := by
  have h : (fun _ : Fin 1 => (X 0 : MvPowerSeries (Fin 1) R)) = X :=
    funext fun i => by rw [Fin.fin_one_eq_zero i]
  rw [h, subst_self]
  rfl

theorem subst_B1 (ι : ℤ_[p] →+* K) (f : MvPowerSeries (Fin 1) K) :
    subst (fun _ : Fin 1 => binomialSeriesFinOne (1 : K) - 1) f = f := by
  rw [binomialSeriesFinOne_one ι, add_sub_cancel_left, subst_X_fin_one_eq_self]

theorem binomialSeriesExponentDeriv_pderiv (ι : ℤ_[p] →+* K) (f : MvPowerSeries (Fin 1) K) :
    binomialSeriesExponentDeriv * pderiv (R := K) 0 f = mulFormalLog * mulInvariantDerivation f := by
  rw [mulInvariantDerivation_apply, binomialSeriesExponentDeriv_eq ι]
  ring

end

end AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative

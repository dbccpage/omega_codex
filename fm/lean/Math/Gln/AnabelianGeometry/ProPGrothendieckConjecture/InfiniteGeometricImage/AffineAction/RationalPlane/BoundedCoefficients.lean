import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalPlane.PowerSeriesLemmas
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SO.A
open PowerSeries
section
variable (p : ℕ) [hp : Fact p.Prime]
theorem hasSubst_exp_sub_one_padicComplex : HasSubst (exp ℂ_[p] - 1) := HasSubst.exp_sub_one
theorem tr_s1 : (1 + X : ℂ_[p]⟦X⟧).subst (exp ℂ_[p] - 1) = exp ℂ_[p] := by
  rw [← coe_substAlgHom (hasSubst_exp_sub_one_padicComplex p), map_add, map_one, substAlgHom_X, add_sub_cancel]
variable {p}
theorem tr_inj {f : ℂ_[p]⟦X⟧} (h : f.subst (exp ℂ_[p] - 1) = 0) : f = 0 := by
  by_contra f0
  obtain ⟨m, u, hu, rfl⟩ := tr_fac f0
  rw [subst_mul (hasSubst_exp_sub_one_padicComplex p), subst_pow (hasSubst_exp_sub_one_padicComplex p), subst_X (hasSubst_exp_sub_one_padicComplex p)] at h
  have e0 : exp ℂ_[p] - 1 ≠ 0 := fun e => by simpa [coeff_exp, coeff_one] using congrArg (coeff 1) e
  have h1 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ e0)
  rw [eq_X_mul_shift_add_const u, subst_add (hasSubst_exp_sub_one_padicComplex p), subst_mul (hasSubst_exp_sub_one_padicComplex p), subst_X (hasSubst_exp_sub_one_padicComplex p), subst_C] at h1
  have h2 := congrArg (constantCoeff (R := ℂ_[p])) h1
  rw [map_add, map_mul, map_sub, constantCoeff_exp, map_one, sub_self, zero_mul, zero_add, map_zero] at h2
  exact hu h2
variable (p)
theorem log_subst_exp_sub_one : (log ℂ_[p]).subst (exp ℂ_[p] - 1) = (X : ℂ_[p]⟦X⟧) := by
  have g : (mk fun n => (-1 : ℂ_[p]) ^ n) * (1 + X) = (1 : ℂ_[p]⟦X⟧) := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp [mul_add, coeff_succ_mul_X, pow_succ, coeff_one]
  refine derivative.ext ?_ ?_
  · rw [derivative_subst (hasSubst_exp_sub_one_padicComplex p), deriv_log, map_sub, derivative_exp, Derivation.map_one_eq_zero, sub_zero, derivative_X]
    have o : (1 : ℂ_[p]⟦X⟧).subst (exp ℂ_[p] - 1) = (1 : ℂ_[p]⟦X⟧) := by rw [← coe_substAlgHom (hasSubst_exp_sub_one_padicComplex p), map_one]
    have t := congrArg (subst (exp ℂ_[p] - 1)) g
    rwa [subst_mul (hasSubst_exp_sub_one_padicComplex p), tr_s1, o] at t
  · rw [constantCoeff_X]
    exact constantCoeff_subst_eq_zero (by rw [map_sub, map_one, ← constantCoeff_eq, constantCoeff_exp, sub_self]) _ constantCoeff_log
theorem derivative_powerSeries_aux (g : ℤ_[p]⟦X⟧) : PowerSeries.derivative (R := ℂ_[p]) ((g.map (zC p)).subst (exp ℂ_[p] - 1)) = (((1 + X) * PowerSeries.derivative (R := ℤ_[p]) g).map (zC p)).subst (exp ℂ_[p] - 1) := by
  have e : (PowerSeries.derivative (R := ℤ_[p]) g).map (zC p) = PowerSeries.derivative (R := ℂ_[p]) (g.map (zC p)) := by
    ext n
    simp [coeff_derivative]
  rw [derivative_subst (hasSubst_exp_sub_one_padicComplex p), map_sub, derivative_exp, Derivation.map_one_eq_zero, sub_zero, map_mul, map_add, map_one, map_X, subst_mul (hasSubst_exp_sub_one_padicComplex p), tr_s1, e, mul_comm]
def trB : Subalgebra ℂ_[p] ℂ_[p]⟦X⟧ where
  carrier := {f | ∃ C : ℝ, ∀ n, ‖coeff n f‖ ≤ C}
  mul_mem' := by
    rintro f g ⟨C, h⟩ ⟨C', h'⟩
    refine ⟨C * C', fun n => ?_⟩
    have c0 := (norm_nonneg _).trans (h 0)
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg c0 ((norm_nonneg _).trans (h' 0))) fun x _ => ?_
    rw [norm_mul]
    exact mul_le_mul (h _) (h' _) (norm_nonneg _) c0
  add_mem' := by
    rintro f g ⟨C, h⟩ ⟨C', h'⟩
    exact ⟨C + C', fun n => by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h n) (h' n))⟩
  algebraMap_mem' r := ⟨‖r‖, fun n => by
    rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_C]
    split_ifs
    · exact le_rfl
    · simp⟩
variable {p}
theorem tr_nn {i k : ℕ} (h : ¬ p ^ (k + 1) ∣ i) : (p : ℝ) ^ (-(k : ℤ)) ≤ ‖(i : ℂ_[p])‖ := by
  rw [← map_natCast (zC p), SenTheoryCharts.norm_zC₂]
  by_contra l
  have l2 := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one (i : ℤ_[p]) (-((k + 1 : ℕ) : ℤ))).2 (by
    have e : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by
      push_cast
      ring
    rw [e]
    exact not_le.1 l)
  rw [← Int.cast_natCast, PadicInt.norm_int_le_pow_iff_dvd] at l2
  exact h (by exact_mod_cast l2)
theorem norm_coeff_log (i : ℕ) : ‖coeff i (log ℂ_[p])‖ = if i = 0 then 0 else ‖(i : ℂ_[p])‖⁻¹ := by
  rw [coeff_log]
  split_ifs
  · simp
  · simp [map_div₀, norm_div]
end
end ProPGrothendieck.SO.A

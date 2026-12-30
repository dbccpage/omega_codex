import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.ExpLogSeries
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialComposition.Composition

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps

noncomputable section

open PowerSeries

variable {Cp : Type} [Field Cp] [CharZero Cp]

theorem one_add_X_mul_dlog :
    (1 + X) * CompatibilityTheory.PowerSeries.derivative Cp (log Cp) = (1 : PowerSeries Cp) := by
  ext n
  rw [CompatibilityTheory.PowerSeries.deriv_log]
  rcases n with _ | m
  · simp [add_mul]
  · rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_one]
    simp [pow_succ]

theorem eq_of_one_add_X_mul_derivative_eq_C_mul (c : Cp) {f g : PowerSeries Cp}
    (hf : (1 + X) * CompatibilityTheory.PowerSeries.derivative Cp f = C c * f) (hg : (1 + X) * CompatibilityTheory.PowerSeries.derivative Cp g = C c * g)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  rw [← sub_eq_zero]
  have hd : (1 + X) * CompatibilityTheory.PowerSeries.derivative Cp (f - g) = C c * (f - g) := by
    rw [map_sub, mul_sub, mul_sub, hf, hg]
  have key : ∀ n, coeff n (f - g) = 0 := by
    intro n
    induction n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, map_sub, h0, sub_self]
    | succ n ih =>
      have e := congrArg (coeff n) hd
      rcases n with _ | m
      · rw [add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero, coeff_derivative,
          coeff_C_mul, ih, mul_zero] at e
        simpa using e
      · rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_derivative, coeff_derivative,
          coeff_C_mul, ih, zero_mul, add_zero, mul_zero] at e
        exact (mul_eq_zero.mp e).resolve_right (Nat.cast_add_one_ne_zero (m + 1))
  ext n
  rw [key n, map_zero]

def binomialPowerSeries (c : Cp) : PowerSeries Cp :=
  mk fun k => (descPochhammer Cp k).eval c / (k.factorial : Cp)

theorem one_add_X_mul_derivative_binomialPowerSeries (c : Cp) : (1 + X) * CompatibilityTheory.PowerSeries.derivative Cp (binomialPowerSeries c) = C c * binomialPowerSeries c := by
  ext n
  rcases n with _ | m
  · rw [add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero, coeff_derivative, coeff_C_mul]
    simp [binomialPowerSeries]
  · rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_derivative, coeff_derivative,
      coeff_C_mul]
    simp only [binomialPowerSeries, coeff_mk]
    rw [descPochhammer_succ_eval (S := Cp) (m + 1) c, Nat.factorial_succ (m + 1)]
    have hf : ((m + 1).factorial : Cp) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h2 : (m : Cp) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    push_cast
    field_simp
    ring

theorem binomialPowerSeries_const (c : Cp) : constantCoeff (binomialPowerSeries c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, binomialPowerSeries, coeff_mk]
  simp

def expMulLogPowerSeries (c : Cp) : PowerSeries Cp := (rescale c (exp Cp)).subst (log Cp)

theorem deriv_rescale_exp (c : Cp) :
    CompatibilityTheory.PowerSeries.derivative Cp (rescale c (exp Cp)) = C c * rescale c (exp Cp) := by
  ext n
  rw [coeff_derivative, coeff_C_mul, coeff_rescale, coeff_rescale, coeff_exp, coeff_exp,
    Nat.factorial_succ]
  have hf : (n.factorial : Cp) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h1 : (n : Cp) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [map_div₀, map_one, map_natCast, Nat.cast_mul, map_mul]
  push_cast
  field_simp
  ring

theorem one_add_X_mul_derivative_expMulLogPowerSeries (c : Cp) : (1 + X) * CompatibilityTheory.PowerSeries.derivative Cp (expMulLogPowerSeries c) = C c * expMulLogPowerSeries c := by
  unfold expMulLogPowerSeries
  rw [derivative_subst HasSubst.log, deriv_rescale_exp, ← smul_eq_C_mul,
    ← coe_substAlgHom HasSubst.log, map_smul, coe_substAlgHom, smul_eq_C_mul]
  linear_combination (C c * subst (log Cp) (rescale c (exp Cp))) * one_add_X_mul_dlog (Cp := Cp)

theorem expMulLogPowerSeries_const (c : Cp) : constantCoeff (expMulLogPowerSeries c) = 1 := by
  have h : rescale c (exp Cp) = 1 + (rescale c (exp Cp) - 1) := by ring
  have h1 : constantCoeff (rescale c (exp Cp) - 1) = 0 := by
    rw [map_sub, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
    simp
  have h2 := constantCoeff_subst_eq_zero (a := log Cp) (constantCoeff_log (A := Cp)) _ h1
  unfold expMulLogPowerSeries
  rw [h, ← coe_substAlgHom HasSubst.log, map_add, map_one, coe_substAlgHom, map_add, map_one]
  rw [show constantCoeff (subst (log Cp) (rescale c (exp Cp) - 1)) = 0 from h2, add_zero]

theorem expMulLogPowerSeries_eq_B (c : Cp) : expMulLogPowerSeries c = binomialPowerSeries c :=
  eq_of_one_add_X_mul_derivative_eq_C_mul c (one_add_X_mul_derivative_expMulLogPowerSeries c) (one_add_X_mul_derivative_binomialPowerSeries c) (by rw [expMulLogPowerSeries_const, binomialPowerSeries_const])

theorem finsupp_fin_one_eq_single_zero (I : Fin 1 →₀ ℕ) : I = Finsupp.single 0 (I 0) :=
  Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; simp

theorem logOneAddSeries_eq : (logOneAddSeries : MvPowerSeries (Fin 1) Cp) =
    PowerSeries.subst (MvPowerSeries.X (0 : Fin 1)) (log Cp) := by
  ext I
  rw [coeff_subst_single, if_pos (finsupp_fin_one_eq_single_zero I), coeff_log]
  show (if I 0 = 0 then 0 else _) = _
  split_ifs <;> simp [map_div₀]

theorem expMulLog_eq (c : Cp) :
    expMulLog c = PowerSeries.subst (MvPowerSeries.X (0 : Fin 1)) (expMulLogPowerSeries c) := by
  rw [expMulLog, logOneAddSeries_eq, expMulLogPowerSeries,
    PowerSeries.subst_comp_subst_apply HasSubst.log (PowerSeries.HasSubst.X (0 : Fin 1))]

theorem expMulLog_coeff (c : Cp) (I : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff I (expMulLog c) = (descPochhammer Cp (I 0)).eval c / ((I 0).factorial : Cp) := by
  rw [expMulLog_eq, expMulLogPowerSeries_eq_B, coeff_subst_single, if_pos (finsupp_fin_one_eq_single_zero I), binomialPowerSeries, coeff_mk]

theorem expMulLog_int {p : ℕ} [Fact p.Prime] (ι : ℤ_[p] →+* Cp) (a : ℤ_[p]) :
    expMulLog (ι a) = AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.padicBinomialSeries₂ ι a := by
  ext I
  rw [expMulLog_coeff, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.coeff_padicBinomialSeries, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp.map_choose_eq_eval_binomialPolynomial, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp.binomialPolynomial,
    Polynomial.eval_mul, Polynomial.eval_C, div_eq_inv_mul]

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps

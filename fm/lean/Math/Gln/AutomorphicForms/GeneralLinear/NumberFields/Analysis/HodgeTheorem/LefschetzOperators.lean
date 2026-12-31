import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.ExteriorInnerProduct

open ComplexConjugate Arakelov.Hodge Arakelov.Hodge.Ext Finset GeneralLinearForms.KahlerHodge.ExteriorInnerProduct
open Complex (I)

noncomputable section
namespace GeneralLinearForms.KahlerHodge.Top
variable {n : ℕ}

theorem lam_apply (a : Ext (E n)) : lam a = ∑ k, contract (bs (k, true)) (contract (bs (k, false)) a) := by simp [lam]

theorem central (a) : om n * a = a * om n := by
  simp only [om, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ι_mul _ a, ← mul_assoc, ι_mul _ (scale _ a)]; simp [mul_assoc]

theorem I_smul_realBasis_false (k : Fin n) : I • bs (k, false) = bs (k, true) := by simp [bs, ← Pi.single_smul']
theorem I_smul_realBasis_true (k : Fin n) : I • bs (k, true) = -bs (k, false) := by simp [bs, ← Pi.single_smul', Pi.single_neg]

theorem lam_ι (w : Cov n) (a) : lam (ι w * a) = ι w * lam a - con (w.comp (I • .id ℝ _)) a := by
  simp only [lam_apply, con_apply, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [I_smul_realBasis_false, I_smul_realBasis_true]; abel

theorem lam_con (w : Cov n) : Commute lam (con w) := by
  refine LinearMap.ext fun a => ?_
  simp only [Module.End.mul_apply, lam_apply, map_sum, con_contract, map_neg, neg_neg]

theorem J_false (k : Fin n) : (co (k, false)).comp (I • .id ℝ _) = -co (k, true) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [co]
theorem J_true (k : Fin n) : (co (k, true)).comp (I • .id ℝ _) = co (k, false) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [co]

theorem con_neg (w : Cov n) : con (-w) = -con w := by simp [con]

theorem dualLefschetz_kahlerForm_mul (a) : lam (om n * a) = om n * lam a + (n : ℂ) • a - num a := by
  have : (n : ℂ) • a = ∑ _ : Fin n, a := by simp [Nat.cast_smul_eq_nsmul]
  simp only [this, om, num, Finset.sum_mul, map_sum, Fintype.sum_prod_type, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_assoc, lam_ι, J_false, J_true, con_neg, con_co]
  simp [realCoordinate_realBasis, mul_sub]; abel

def degreeOperatorEnd : Module.End ℂ (Ext (E n)) := ∑ j, LinearMap.mulLeft ℂ (ι (co j)) ∘ₗ contract (bs j)

theorem degreeOperatorEnd_apply (a : Ext (E n)) : degreeOperatorEnd a = num a := by simp [degreeOperatorEnd, num]

theorem num_ι (w : Cov n) (a) : num (ι w * a) = ι w * a + ι w * num a := by
  simp only [num, contract_ι_mul, mul_sub, Finset.sum_sub_distrib, mul_smul_comm, ← smul_mul_assoc, ← Finset.sum_mul, sum_ι, ← mul_assoc,
    fun j => ι_swap (co j) w, Finset.mul_sum]
  simp

theorem num_contract (i) (a : Ext (E n)) : num (contract (bs i) a) = contract (bs i) (num a) - contract (bs i) a := by
  simp only [num, map_sum, contract_ι_mul, realCoordinate_realBasis, fun j => contract_anti (bs i) (bs j)]
  simp [Finset.sum_add_distrib]

theorem num_lam (a : Ext (E n)) : num (lam a) = lam (num a) - (2 : ℂ) • lam a := by
  simp only [lam_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
  rw [← degreeOperatorEnd_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [degreeOperatorEnd_apply, num_contract, map_sub, two_smul]; abel

theorem degreeOperator_kahlerForm_mul (a) : num (om n * a) = (2 : ℂ) • (om n * a) + om n * num a := by
  rw [← degreeOperatorEnd_apply]
  simp only [om, Finset.sum_mul, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [degreeOperatorEnd_apply, mul_assoc, num_ι, mul_add, two_smul]; abel

theorem num_pow (k : ℕ) : num (om n ^ k) = (2 * k : ℂ) • om n ^ k := by
  induction k with
  | zero => simp [num]
  | succ k ih => rw [pow_succ', degreeOperator_kahlerForm_mul, ih, mul_smul_comm]; push_cast; module

theorem lam_pow (k : ℕ) : lam (om n ^ (k + 1)) = ((k + 1) * (n - k) : ℂ) • om n ^ k := by
  induction k with
  | zero => have := dualLefschetz_kahlerForm_mul (n := n) 1; simpa [num, lam_apply] using this
  | succ k ih => rw [pow_succ', dualLefschetz_kahlerForm_mul, ih, num_pow, mul_smul_comm, ← pow_succ']; push_cast; module

theorem pair_lam_pow (k : ℕ) (l : List (E n)) (h : 2 * n < l.length + 2 * k) (a) : pair l ((lam ^ k : Module.End ℂ _) a) = 0 := by
  induction k generalizing l with
  | zero => exact pair_long l h _
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, lam_apply, map_sum]
    exact Finset.sum_eq_zero fun j _ => ih (_ :: _ :: l) (by simp; omega)

theorem nil : (lam : Module.End ℂ (Ext (E n))) ^ (n + 1) = 0 :=
  LinearMap.ext fun a => ExteriorInnerProduct.ext _ fun l => pair_lam_pow _ l (by omega) a

theorem mul_conj (z : ℂ) : z * conj z = z.re * z.re + z.im * z.im := by rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; rfl

theorem scale_kahlerForm (z : ℂ) : scale z (om n) = (z * conj z) • om n := by
  simp only [om, map_sum, map_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have f : (co (k, false)).comp (z • .id ℝ _) = (z.re : ℂ) • co (k, false) - (z.im : ℂ) • co (k, true) :=
    ContinuousLinearMap.ext fun v => by simp [co]
  have t : (co (k, true)).comp (z • .id ℝ _) = (z.im : ℂ) • co (k, false) + (z.re : ℂ) • co (k, true) :=
    ContinuousLinearMap.ext fun v => by simp [co]; ring
  simp only [scale, map_ι, f, t, map_sub, map_add, map_smul, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, ι_sq, ι_swap (co (k, true)) (co (k, false)), mul_conj]
  module

theorem contract_lin (s t : ℝ) (u v : E n) (a) : contract (s • u + t • v) a = (s : ℂ) • contract u a + (t : ℂ) • contract v a := by
  induction a with
  | one => simp
  | add a b h k => simp only [map_add, h, k]; module
  | ι_mul w a h => simp only [contract_ι_mul, h, map_add, map_smul, Complex.real_smul, mul_add, mul_smul_comm]; module

theorem contract_self (u : E n) (a) : contract u (contract u a) = 0 := by
  have := contract_anti u u a
  have e : (2 : ℂ) • contract u (contract u a) = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 this
  simpa using e

theorem lam_scale (z : ℂ) (a : Ext (E n)) : lam (scale z a) = (z * conj z) • scale z (lam a) := by
  simp only [lam_apply, map_sum, Finset.smul_sum, scale, contract_map, ← map_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  have e (v : E n) : (z • ContinuousLinearMap.id ℝ _) v = z.re • v + z.im • I • v := by
    ext i; simp [Complex.ext_iff]; ring
  have t : z.re • bs (k, true) + z.im • -bs (k, false) = z.re • bs (k, true) + (-z.im) • bs (k, false) := by simp
  simp only [e, I_smul_realBasis_false, I_smul_realBasis_true, t, contract_lin, map_add, map_smul, contract_self, contract_anti (bs (k, false)) (bs (k, true)), mul_conj]
  push_cast; module

end GeneralLinearForms.KahlerHodge.Top

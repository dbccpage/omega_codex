import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K]

theorem rpow_le (x : Kˣ) (e : ℝ) (k : ℕ) (M : ℝ) (he : |e| ≤ k) (hM : max ‖x.val‖ ‖x.val‖⁻¹ ≤ M) :
    ‖x.val‖ ^ e ≤ M ^ k := by
  have hx : 0 < ‖x.val‖ := norm_pos_iff.2 x.ne_zero
  have hm : 1 ≤ max ‖x.val‖ ‖x.val‖⁻¹ := by
    rcases le_total 1 ‖x.val‖ with h | h
    · exact h.trans (le_max_left _ _)
    · exact (one_le_inv₀ hx).2 h |>.trans (le_max_right _ _)
  have h1 : ‖x.val‖ ^ e ≤ (max ‖x.val‖ ‖x.val‖⁻¹) ^ |e| := by
    rcases le_total 1 ‖x.val‖ with h | h
    · calc ‖x.val‖ ^ e ≤ ‖x.val‖ ^ |e| := Real.rpow_le_rpow_of_exponent_le h (le_abs_self e)
        _ ≤ _ := Real.rpow_le_rpow hx.le (le_max_left _ _) (abs_nonneg e)
    · have hi : 1 ≤ ‖x.val‖⁻¹ := (one_le_inv₀ hx).2 h
      calc ‖x.val‖ ^ e = (‖x.val‖⁻¹) ^ (-e) := by
            rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]
        _ ≤ (‖x.val‖⁻¹) ^ |e| := Real.rpow_le_rpow_of_exponent_le hi (neg_le_abs e)
        _ ≤ _ := Real.rpow_le_rpow (inv_nonneg.2 hx.le) (le_max_right _ _) (abs_nonneg e)
  calc ‖x.val‖ ^ e ≤ _ := h1
    _ ≤ (max ‖x.val‖ ‖x.val‖⁻¹) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hm he
    _ = (max ‖x.val‖ ‖x.val‖⁻¹) ^ k := Real.rpow_natCast _ _
    _ ≤ M ^ k := pow_le_pow_left₀ (by positivity) hM k

theorem bn_sz_mul_mul_left {n : ℕ} (g x : GL (Fin n) K) (C : ℝ) (hC : 0 ≤ C) (hx : HasEntriesBoundedBy C x) : HasEntriesBoundedBy (GodementJacquet.sz g * C) (g * x) := by
  have hs : ∀ a b, ‖g.val a b‖ ≤ GodementJacquet.sz g ∧ ‖g.inv a b‖ ≤ GodementJacquet.sz g := by
    intro a b
    have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := by
      have := Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)
      exact this.trans (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a))
    unfold GodementJacquet.sz
    constructor <;> linarith [norm_nonneg (g.val a b), norm_nonneg (g.inv a b)]
  have hrow : ∀ a, ∑ d, ‖g.val a d‖ ≤ GodementJacquet.sz g := fun a => by
    unfold GodementJacquet.sz
    have h1 : ∑ d, ‖g.val a d‖ ≤ ∑ d, (‖g.val a d‖ + ‖g.inv a d‖) := Finset.sum_le_sum fun d _ => by simp
    have h2 := Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a)
    linarith [h1.trans h2]
  have hcol : ∀ b, ∑ d, ‖g.inv d b‖ ≤ GodementJacquet.sz g := fun b => by
    unfold GodementJacquet.sz
    have h1 : ∑ d, ‖g.inv d b‖ ≤ ∑ d, ∑ b', (‖g.val d b'‖ + ‖g.inv d b'‖) := Finset.sum_le_sum fun d _ => by
      have := Finset.single_le_sum (f := fun b' => ‖g.val d b'‖ + ‖g.inv d b'‖) (fun _ _ => by positivity) (Finset.mem_univ b)
      exact le_trans (by linarith [norm_nonneg (g.val d b)]) this
    linarith
  intro a b
  constructor
  · show ‖(g.val * x.val) a b‖ ≤ _
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d, ‖g.val a d * x.val d b‖ ≤ ∑ d, ‖g.val a d‖ * C := Finset.sum_le_sum fun d _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hx d b).1 (norm_nonneg _)
      _ = (∑ d, ‖g.val a d‖) * C := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow a) hC
  · show ‖(x.inv * g.inv) a b‖ ≤ _
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d, ‖x.inv a d * g.inv d b‖ ≤ ∑ d, C * ‖g.inv d b‖ := Finset.sum_le_sum fun d _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hx a d).2 (norm_nonneg _)
      _ = C * ∑ d, ‖g.inv d b‖ := by rw [Finset.mul_sum]
      _ ≤ _ := by rw [mul_comm (GodementJacquet.sz g)]; exact mul_le_mul_of_nonneg_left (hcol b) hC

theorem one_le_sz {n : ℕ} (g : GL (Fin n) K) : 1 ≤ GodementJacquet.sz g := by
  unfold GodementJacquet.sz
  have : 0 ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  linarith

theorem bn_sz_self {n : ℕ} (g : GL (Fin n) K) : HasEntriesBoundedBy (GodementJacquet.sz g) g := by
  have h := bn_sz_mul_mul_left g 1 1 zero_le_one (fun a b => by
    constructor <;> simp [Matrix.one_apply] <;> split_ifs <;> simp)
  rwa [mul_one, mul_one] at h
end

end GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula

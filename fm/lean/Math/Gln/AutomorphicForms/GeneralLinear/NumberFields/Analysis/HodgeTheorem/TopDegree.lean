import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.LefschetzOperators

open ComplexConjugate Arakelov.Hodge Arakelov.Hodge.Ext Finset GeneralLinearForms.KahlerHodge.ExteriorInnerProduct
open Complex (I)

noncomputable section
namespace GeneralLinearForms.KahlerHodge.Top
variable {n : ℕ}

theorem coef_ne {k : ℕ} (h : k < n) : ((k + 1) * (n - k) : ℂ) ≠ 0 :=
  mul_ne_zero (by exact_mod_cast k.succ_ne_zero) (sub_ne_zero.2 (by exact_mod_cast h.ne'))

theorem pow_ne (k : ℕ) (h : k ≤ n) : om n ^ k ≠ 0 := by
  induction k with
  | zero => exact fun e => by simpa using congrArg Ext.const e
  | succ k ih => exact fun e => ih (by omega) ((smul_eq_zero.1 ((lam_pow k).symm.trans (by rw [e, map_zero]))).resolve_left (coef_ne h))

theorem ne : top (om n ^ n) ≠ 0 := fun e => pow_ne n le_rfl (definite _ e)

theorem pair_deg {r : ℕ} {a : Ext (E n)} (h : scale 2 a = (2 : ℂ) ^ r • a) (l) (e : l.length ≠ r) : pair l a = 0 := by
  have := pair_scale a 2 l
  simp only [Complex.ofReal_ofNat, h, map_smul, smul_eq_mul, mul_eq_mul_right_iff] at this
  exact this.resolve_left fun t => e (Nat.pow_right_injective le_rfl (by exact_mod_cast t.symm))

theorem scale_vol : scale 2 (om n ^ n) = (2 : ℂ) ^ (2 * n) • om n ^ n := by
  rw [map_pow, scale_kahlerForm, smul_pow, pow_mul, map_ofNat, sq]

theorem ι_vol (w) : ι w * om n ^ n = 0 := by
  refine eq_zero_of_pair_realBasis_eq_zero _ fun r m l => pair_deg (r := 2 * n + 1) ?_ _ (by simp; omega)
  have := scale_ι w 2
  simp only [Complex.ofReal_ofNat] at this
  rw [map_mul, scale_vol, this, smul_mul_smul_comm, pow_succ']

theorem vol_mul (a) : om n ^ n * a = Ext.const a • om n ^ n := by
  induction a with
  | one => simp
  | add a b h k => simp only [mul_add, h, k, map_add, add_smul]
  | ι_mul w a h => rw [← mul_assoc, (Commute.pow_left (central (ι w)) n).eq, ι_vol]; simp

def β (n : ℕ) : Module.Basis (Fin (2 * n)) ℝ (E n) := Module.finBasisOfFinrankEq ℝ _ (by simp [Module.finrank_pi_fintype, mul_comm])

theorem pair_top (v : Fin (2 * n) → E n) (a) : pair (.ofFn v) a = (β n).det v * pair (.ofFn (β n)) a := by
  have e (p : ℂ →ₗ[ℝ] ℝ) : p (pair (.ofFn v) a) = (β n).det v * p (pair (.ofFn (β n)) a) := by
    have := congrArg (· v) ((p.compAlternatingMap (toAlt (2 * n) a).toAlternatingMap).eq_smul_basis_det (β n))
    simpa [mul_comm] using this
  exact Complex.ext (by simpa using e Complex.reLm) (by simpa using e Complex.imLm)

theorem top_eq : ∃ c : ℂ, ∀ a, top a = c * pair (.ofFn (β n)) a := by
  refine ⟨((2 * n).factorial : ℂ)⁻¹ * ∑ l : Fin (2 * n) → RealCoordinateIndex n, conj (pair (.ofFn (bs ∘ l)) (om n ^ n)) * (β n).det (bs ∘ l), fun a => ?_⟩
  rw [top, ip, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, mul_assoc, Finset.sum_mul]
  · exact congrArg _ (Finset.sum_congr rfl fun l _ => by rw [pair_top _ a, mul_assoc])
  · intro r m
    rw [Finset.sum_eq_zero, mul_zero]
    intro l _
    rw [pair_deg scale_vol _ (by simpa using (Finset.mem_range.1 m).ne), map_zero, zero_mul]

theorem line (a : Ext (E n)) (h : scale 2 a = (2 : ℂ) ^ (2 * n) • a) : ∃ c : ℂ, a = c • om n ^ n := by
  obtain ⟨c, e⟩ := top_eq (n := n)
  have nz : pair (.ofFn (β n)) (om n ^ n) ≠ 0 := fun t => ne (by rw [e, t, mul_zero])
  refine ⟨pair (.ofFn (β n)) a / pair (.ofFn (β n)) (om n ^ n), sub_eq_zero.1 (eq_zero_of_pair_realBasis_eq_zero _ fun r _ l => ?_)⟩
  obtain rfl | m := eq_or_ne r (2 * n)
  · rw [pair_top, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ nz, sub_self, mul_zero]
  · rw [map_sub, map_smul, pair_deg h _ (by simpa), pair_deg scale_vol (.ofFn (bs ∘ l)) (by simpa using m)]; simp

theorem top_map (T : E n →L[ℝ] E n) (a) : top (Ext.map T a) = T.det * top a := by
  obtain ⟨c, e⟩ := top_eq (n := n)
  have := (β n).det_comp T.toLinearMap (β n)
  rw [Module.Basis.det_self, mul_one] at this
  rw [e, e, pair_map, List.map_ofFn, pair_top, mul_left_comm]
  exact congrArg (fun t : ℝ => (t : ℂ) * _) this

theorem top_con (w : Cov n) (a) : top (con w a) = 0 := by
  rw [top, ← conj_exteriorInner, ← conj_exteriorInner, show con w = con (cj (cj w)) by simp [con], ← adj, ι_vol, ← exteriorInnerLinear_apply]; simp

theorem top_par (a : Ext (E n)) : top (scale (-1) a) = top a := by
  obtain ⟨c, e⟩ := top_eq (n := n)
  have := pair_scale a (-1) (.ofFn (β n))
  rw [e, e]; congr 1; simpa using this

theorem top_comm (a b : Ext (E n)) : top (a * b) = top (scale (-1) b * a) := by
  induction b generalizing a with
  | one => simp
  | add b c h k => simp only [top, ← exteriorInnerLinear_apply, mul_add, add_mul, map_add] at *; rw [h, k]
  | ι_mul w b h =>
    have (x : Ext (E n)) : x * ι w = ι w * scale (-1) x := by rw [ι_mul]; simp
    rw [← mul_assoc, h, ← mul_assoc, this, ← top_par]; simp [mul_assoc]

theorem ip_om_mul_eq_ip_lam (a b) : ip (om n * a) b = ip a (lam b) := by
  simp only [om, Finset.sum_mul, lam_apply, ← exteriorInnerLinear_apply, map_sum, LinearMap.sum_apply]
  simp only [exteriorInnerLinear_apply, mul_assoc, adj, conjCovector_realCoordinate, con_co]

theorem exists_inner_kahlerForm_pow_eq (k m : ℕ) (h : m + k ≤ n) : ∃ c : ℂ, ∀ a, ip (om n ^ m) a = c * ip (om n ^ (m + k)) (om n ^ k * a) := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨c, e⟩ := ih (by omega)
    have nz := (map_ne_zero (starRingEnd ℂ)).2 (coef_ne (k := m + k) (n := n) h)
    refine ⟨c / conj (((m + k : ℕ) + 1) * (n - (m + k : ℕ)) : ℂ), fun a => ?_⟩
    rw [e, pow_succ' _ k, mul_assoc (om n), ← conj_exteriorInner (om n * _), ip_om_mul_eq_ip_lam, conj_exteriorInner, ← add_assoc, lam_pow, ← exteriorInnerLinear_apply (_ • _), map_smulₛₗ,
      LinearMap.smul_apply, exteriorInnerLinear_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ nz]

theorem trace : ∃ c : ℂ, ∀ a, Ext.const (lam a) = c * top (om n ^ (n - 1) * a) := by
  obtain _ | n := n
  · exact ⟨0, by simp [lam_apply]⟩
  obtain ⟨c, e⟩ := exists_inner_kahlerForm_pow_eq (n := n + 1) n 1 (by omega)
  exact ⟨c, fun a => by rw [← ExteriorInnerProduct.one, ← ip_om_mul_eq_ip_lam, mul_one, ← pow_one (om _), e, add_comm 1 n]; simp [top]⟩

end GeneralLinearForms.KahlerHodge.Top

open GeneralLinearForms.KahlerHodge.Top in
theorem GeneralLinearForms.KahlerHodge.s_top (n : ℕ) : GeneralLinearForms.KahlerHodge.St_top n :=
  ⟨central, lam_ι, lam_con, dualLefschetz_kahlerForm_mul, lam_pow, num_ι, num_lam, nil, scale_kahlerForm, lam_scale, ne, vol_mul, line, top_map, top_con, top_comm, trace⟩

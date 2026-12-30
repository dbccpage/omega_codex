import Gln.GaussianModel.AllRanks.Values.ElementaryDivisors

noncomputable section

namespace Grand.Value
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Filter Topology MeasureTheory Weight
open scoped ENNReal

variable {E : Type} [VField E] {e x x' m m' : E} {n : ℕ} {a b : Fin n → E}

theorem exists_isometry {f : E} (h : 0 ≤ v e) (k : 0 ≤ v f) (i : e * e = e) (j : f * f = f) (r : ‖f‖ = ‖e‖) : ∃ w, Within 0 0 w ∧ e * w = w * f := by
  simpa using Valued.Basic.exists_conj_chain {0} (p := fun _ => e) (q := fun _ => f) (fun _ => ⟨h, k, r⟩) fun _ _ _ _ => ⟨i, j⟩

theorem exists_saturated (h : 0 ≤ v e) (i : e * e = e) (r : ‖x‖ = ‖e‖) : ∃ y w, 0 ≤ v y ∧ 0 ≤ v w ∧ y * e = y ∧ y * (w * x) = x ∧
    ∀ s B, gap s B (ran x) = 1 - rk B - rksQuot s B y := by
  obtain ⟨f, k, j, q⟩ := exists_int_idem (ran x)
  obtain ⟨w, o, c⟩ := exists_isometry k h j i (by rw [← r, ← rk_ran, ← q, rk_ran])
  obtain ⟨w', u, -, p⟩ := Valued.Basic.exists_int_inv o
  refine ⟨f * w, w', v_mul_nonneg k o.le, p, by rw [c, mul_assoc, i], by rw [mul_assoc, ← mul_assoc w, u, one_mul, (ran_le_idem j).1 q.ge], fun s B => ?_⟩
  obtain ⟨π, z⟩ := exists_projAlong B
  rw [← q, gap_eq k j, z.rksQuot, z.rksQuot, ← mul_assoc, rks_mul_isometry o]

theorem exists_mean_eq (c : Corner e a b) (h : 0 ≤ v e) (i : e * e = e) (r : ‖x‖ = ‖e‖) (r' : ‖x'‖ = ‖e‖) (f : pole x' ≠ ∞) (l : e * x' = e) :
    ∃ k : ℝ, ∀ B m, rk B = 1 - ‖e‖ → excess 0 B (ran x) ≠ ∞ → excess 0 B (ran x') ≠ ∞ → ran (x - x' * e * m) ≤ B → HasMean (∑ j, a j * m * b j) →
      n * ((excess 0 B (ran x)).toReal - (excess 0 B (ran x')).toReal) = mean (∑ j, a j * m * b j) + k := by
  obtain ⟨y, w, y0, -, ye, yx, g⟩ := exists_saturated h i r
  obtain ⟨y', w', y0', w0, ye', yx', g'⟩ := exists_saturated h i r'
  let Φ (z : E) := ∑ j, a j * z * b j
  have mul (z z') : Φ z * Φ z' = Φ (z * e * z') := c.map_mul z z'
  have int {z} (p : 0 ≤ v z) : 0 ≤ v (Φ z) := le_v_sum fun j _ => v_mul_nonneg (v_mul_nonneg (c.left j) p) (c.right j)
  have s' : HasMean (Φ (w' * x')) := by
    have : Φ (e * y') * Φ (w' * x') = 1 := by rw [mul, mul_assoc e, ye', mul_assoc, yx', l]; simpa only [Φ, c.mul_right] using c.sum
    refine ⟨by simp [len_eq_pole (mul_eq_one_symm this), pole_eq_zero.2 (int (v_mul_nonneg h y0'))], ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun j _ => ?_) (poleAt_sum_le ..)⟩
    exact ne_top_of_le_ne_top f ((Valued.LengthLaw.pole_mul_int (c.right j) _).trans ((Valued.LengthLaw.pole_int_mul (c.left j) _).trans (Valued.LengthLaw.pole_int_mul w0 _)))
  refine ⟨mean (Φ (w' * x')) - mean (Φ (w * x)), fun B m rB fin fin' le hm => ?_⟩
  obtain ⟨p, k⟩ := exists_projAlong B
  obtain ⟨u, o, q⟩ := exists_isometry h k.int i k.idem (by rw [k.rank, rB, sub_sub_cancel])
  have key {y Y} (y0 : 0 ≤ v y) (ye : y * e = y) (g : ∀ s B, gap s B Y = 1 - rk B - rksQuot s B y) (fin : excess 0 B Y ≠ ∞) :
      HasMean (Φ (u * p * y)) ∧ mean (Φ (u * p * y)) = n * (excess 0 B Y).toReal := by
    have z := int (v_mul_nonneg (v_mul_nonneg o.le k.int) y0)
    have : len (Φ (u * p * y)) = n * excess 0 B Y := by
      rw [excess, ← lintegral_const_mul' _ _ (by simp), ← ENNReal.ofReal_natCast]
      refine lintegral_congr fun s => ?_
      rw [← ENNReal.ofReal_mul (by simp), g, rB, sub_sub_cancel, mul_sub, c.rank, c.rks_map (by rw [← q, ← mul_assoc, ← mul_assoc, i]) (by rw [mul_assoc, ye]),
        mul_assoc, rks_isometry_mul o, k.rksQuot]
    exact ⟨⟨this ▸ by finiteness, by simp [pole_eq_zero.2 z]⟩, by simp [mean_eq_len z, this]⟩
  obtain ⟨d, μ⟩ := key y0 ye g fin
  obtain ⟨d', μ'⟩ := key y0' ye' g' fin'
  have eq : Φ (u * p * y) * Φ (w * x) = Φ (u * p * y') * Φ (w' * x') * Φ m := by
    have := k.ran_le.1 le
    rw [mul_sub, sub_eq_zero] at this
    rw [mul, mul, mul, mul_assoc _ y, ye, mul_assoc _ y, yx, mul_assoc _ y', ye', mul_assoc _ y', yx']
    simp only [mul_assoc, this]
  have s : HasMean (Φ (w * x)) := by
    simpa only [← eq, Ring.inverse_mul_cancel_left _ _ (isUnit_of_len d.len)] using d.inverse.mul ((d'.mul s').mul (b := Φ m) hm)
  have := congrArg mean eq
  rw [mean_mul d s, mean_mul (d'.mul s') hm, mean_mul d' s'] at this
  linarith

theorem poleAt_pow_le (s : ℝ) (m : E) (k : ℕ) : poleAt (k * s) (m ^ k) ≤ k * poleAt s m := by
  induction k with
  | zero => simp [poleAt_eq_zero]
  | succ k h => simpa [add_mul, pow_succ] using (poleAt_mul_le (k * s) s (m ^ k) m).trans (add_le_add h le_rfl)

theorem hasMean_pow (h : HasMean m) (k : ℕ) : HasMean (m ^ k) ∧ mean (m ^ k) = k * mean m := by
  induction k with
  | zero => exact ⟨⟨by simp, by simp⟩, by simp⟩
  | succ k i => rw [pow_succ]; exact ⟨i.1.mul h, by simp [mean_mul i.1 h, i.2, add_mul]⟩

theorem eventually_rks_lt (h : HasMean m) (h' : HasMean m') {s ε : ℝ} (l : s < mean m + mean m') (p : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ k > (0 : ℕ), ∀ b, IsPow (m ^ k * m' ^ k) l b → rks (k * l * s) b < ε := by
  let τ (r : ℝ) := poleAt (-r) m + poleAt (-r) m' + (poleAt (-r) (Ring.inverse m') + poleAt (-r) (Ring.inverse m))
  have t : Tendsto τ atTop (𝓝 (0 + 0 + (0 + 0))) := (((tendsto_poleAt_atBot h.pole).add (tendsto_poleAt_atBot h'.pole)).add
    ((tendsto_poleAt_atBot h'.inverse.pole).add (tendsto_poleAt_atBot h.inverse.pole))).comp tendsto_neg_atTop_atBot
  obtain ⟨η, q, d⟩ : ∃ η > 0, η = (mean m + mean m' - s) * ε / 3 := ⟨_, by have := sub_pos.2 l; positivity, rfl⟩
  obtain ⟨r, r0, t⟩ := ((eventually_ge_atTop 0).and (t.eventually_le_const (u := .ofReal η) (by simpa))).exists
  filter_upwards [(Valued.LengthLaw.tendsto_sqrt_div (4 * r)).eventually_le_const q, eventually_gt_atTop 0] with n o n0 k k0 b z
  have := z.poleAt_mean_le (r := k * (2 * r)) ((hasMean_pow h k).1.mul (hasMean_pow h' k).1) (by positivity)
  have f (m m' : E) : poleAt (-(k * (2 * r))) (m ^ k * m' ^ k) ≤ k * (poleAt (-r) m + poleAt (-r) m') := by
    convert (poleAt_mul_le ..).trans (add_le_add (poleAt_pow_le (-r) m k) (poleAt_pow_le (-r) m' k)) using 1 <;> ring_nf
  rw [mean_mul (hasMean_pow h k).1 (hasMean_pow h' k).1, (hasMean_pow h k).2, (hasMean_pow h' k).2,
    Ring.inverse_mul (.inl ((isUnit_of_len h.len).pow k)), ← Ring.inverse_pow, ← Ring.inverse_pow] at this
  grw [f, f, ← mul_add (k : ℝ≥0∞), show _ + _ + _ ≤ _ from t] at this
  replace := le_add_self.trans ((add_le_poleAt (s := k * n * s) (by grw [l]; exact le_of_eq (by ring)) b).trans this)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_mul (by simp),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  rw [div_le_iff₀ (by positivity)] at o
  have g : 0 < (k : ℝ) * n * (mean m + mean m' - s) := by have := sub_pos.2 l; positivity
  refine lt_of_mul_lt_mul_left ?_ g.le
  subst d
  linarith [mul_le_mul_of_nonneg_left o k.cast_nonneg, mul_pos g p]

end Grand.Value

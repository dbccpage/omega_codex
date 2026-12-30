import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.RadialBumpMoments
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.VanishingHessians
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Defs
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open MeasureTheory Real Finset
open Complex (normSq)
open scoped ContDiff

variable {ε c : ℝ} {φ : ℂ → ℝ}

theorem atomTerm_eq (φ : ℂ → ℝ) {x : Point 1} (ne : x.2.1 0 ≠ 0) (t : Atom 1) (τ : ℝ) : atomTerm (fun v => φ (v 0)) x t τ =
    share φ (x.1 0 0 * t 0) (‖x.2.1 0 * x.2.2 0 * t 0‖ ^ 2) ((‖x.2.1 0‖ ^ 2)⁻¹ * exp (-2 * τ)) := by
  have p := mul_pos (exp_pos τ) (norm_pos_iff.2 ne)
  let u := Circle.exp (x.2.1 0).arg
  have hu : (‖x.2.1 0‖ : ℂ) * u = x.2.1 0 := Complex.norm_mul_exp_arg_mul_I _
  rw [share, ← integral_add_left_eq_self _ (x.1 0 0 * (t 0 : ℂ)), ← inv_smul_smul₀ (inv_ne_zero (pow_ne_zero (Module.finrank ℝ ℂ) p.ne')) (∫ _, _),
    ← Measure.integral_comp_smul_of_nonneg volume (hR := p.le), ← (rotation u).measurePreserving.integral_comp (rotation u).toHomeomorph.measurableEmbedding,
    ← integral_smul, atomTerm, blur, ← integral_const_mul]
  congr with ζ
  have e : (exp τ * ‖x.2.1 0‖) • rotation u ζ = ζ * (exp τ • x.2.1 0) := by
    simp only [rotation_apply, Complex.real_smul, Complex.ofReal_mul]; linear_combination (exp τ : ℝ) * ζ * hu
  have e₂ : exp (-2 * τ) = (exp τ ^ 2)⁻¹ := by rw [← exp_nat_mul, ← exp_neg]; simp
  rw [e, ← mul_assoc, ← exp_add, e₂]
  simp only [address, alphaAt, atomVec, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_sub_cancel_left, norm_mul, norm_smul, norm_of_nonneg (exp_nonneg _), Complex.finrank_real_complex]
  have := norm_pos_iff.2 ne
  field_simp; ring_nf

theorem IsRadialAnnularBump.integrable_zero (h : IsRadialAnnularBump ε φ) (pc : 0 < c) : Integrable fun τ => share φ 0 0 (c * exp (-2 * τ)) := by
  obtain ⟨r, pr, le⟩ := h.inner
  have cφ := h.1.continuous
  have cont : Continuous (share φ 0 0) := continuousOn_univ.1 (continuousOn_integral_of_compact_support h.compact (by fun_prop)
    fun _ _ _ m => by simp [image_eq_zero_of_notMem_tsupport m])
  refine ((hasIntegral_pow (a := π * r ^ 2) (by positivity) pc 0).1.const_mul (∫ b, ‖φ b‖)).mono' (by fun_prop) (.of_forall fun τ => ?_)
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((cφ.integrable_of_hasCompactSupport h.compact).norm.mul_const _) (.of_forall fun b => ?_)
  obtain z | ne := eq_or_ne (φ b) 0
  · simp [z]
  grw [norm_mul, norm_of_nonneg (r := _ * _) (by positivity), sub_zero, add_zero, pow_one, ← le b ne]

theorem exists_share (t : Bool) (pε : 0 < ε) : ∃ η φ K, IsRadialAnnularBump η φ ∧ ∫ b, φ b = 0 ∧ ∀ {v : ℂ} {q c : ℝ}, 0 < c → ‖v‖ ≤ q → 2⁻¹ ≤ q →
    let f (τ : ℝ) := share φ v (q ^ 2 - ‖v‖ ^ 2) (c * exp (-2 * τ))
    Integrable f ∧ ∫ τ, ‖f τ‖ ≤ K / q ^ 4 ∧ ‖(∫ τ, f τ) - zonal t (‖v‖ ^ 2) (q ^ 2 - ‖v‖ ^ 2) / (2 * π)‖ ≤ ε / q ^ 4 := by
  obtain ⟨ψ, hψ, z⟩ := exists_isRadialAnnularBump ((range 5).erase (t.toNat + 1))
  have ne : moment ψ (t.toNat + 1) ≠ 0 := by simp [z]
  obtain ⟨η, pη, l₁, l₂⟩ : ∃ η > 0, η ≤ 12⁻¹ ∧ 933120 / π * ((∫ b, |ψ b|) / |moment ψ (t.toNat + 1)|) * 8 * η ≤ ε :=
    ((eventually_le_nhds (by simp)).and ((Continuous.tendsto (by fun_prop) 0).eventually_le_const (by simpa))).exists_gt
  obtain ⟨φ, h, mom, size⟩ : ∃ φ, IsRadialAnnularBump η φ ∧ (∀ a < 5, moment φ a = if a = t.toNat + 1 then 1 else 0) ∧
      933120 / π * (∫ b, |φ b|) * η ^ 5 ≤ ε / 8 := by
    refine ⟨_, by simpa only [mul_one] using hψ.scale pη ((η ^ 2) ^ (t.toNat + 1 + 1) * moment ψ (t.toNat + 1))⁻¹, fun a l => ?_, ?_⟩
    · rw [moment_scale _ pη]; split_ifs with e
      · rw [e]; field_simp
      · simp [(z a).2, e, l]
    have := moment_scale (|ψ ·|) pη |((η ^ 2) ^ (t.toNat + 1 + 1) * moment ψ (t.toNat + 1))⁻¹| 0
    generalize moment ψ (t.toNat + 1) = m at this ne l₂
    simp only [moment, pow_zero, mul_one] at this
    simp only [abs_mul, this]
    grw [← l₂, abs_inv, abs_mul, abs_of_pos (pow_pos (pow_pos pη 2) _),
      ← pow_le_pow_of_le_one (sq_nonneg η) (by nlinarith) (show t.toNat + 1 + 1 ≤ 3 by cases t <;> simp)]
    exact le_of_eq (by field_simp; ring)
  let μ (m : ℕ) : ℝ := (if t then [0, 0, 1, -6, 6] else [0, -1, 2, 0, 0]).getD m 0
  have M (v : ℂ) : ∀ m ∈ range 5, ∫ b, φ b * (‖v‖ ^ 2 - ‖b - v‖ ^ 2) ^ m = μ m * (‖v‖ ^ 2) ^ (m - (t.toNat + 1)) := fun m l => by
    have e (b : ℂ) : φ b * (‖v‖ ^ 2 - ‖b - v‖ ^ 2) ^ m =
        ∑ i ∈ range (m + 1), ((-1) ^ i * (‖v‖ ^ 2) ^ (m - i) * m.choose i) * (φ b * (‖b - v‖ ^ 2) ^ i) := by
      rw [sub_eq_neg_add, add_pow, mul_sum]; congr! 1; rw [neg_pow]; ring
    simp only [e]
    rw [integral_finsetSum _ fun _ _ => Integrable.const_mul (by exact h.integrable (E := ℝ) (by fun_prop)) _]
    simp only [integral_const_mul, h.integral_dist]
    generalize ‖v‖ ^ 2 = V
    rw [mem_range] at l
    cases t <;> interval_cases m <;> simp [sum_range_succ, mom, μ, Nat.choose] <;> ring
  refine ⟨η, φ, ε + 26 / π, h, by simpa [moment] using mom 0, fun {v q c} pc lv lq => ?_⟩
  have pq : 0 < q := by linarith
  obtain ⟨R, iR, le, e⟩ := h.expand pη pc lv (by linarith)
  replace le : ∫ τ, ‖R τ‖ ≤ ε / q ^ 4 := by
    grw [le, size, show q ^ 7 = q ^ 3 * q ^ 4 by ring, ← pow_le_pow_left₀ (by simp) lq 3]; exact le_of_eq (by ring)
  choose I val using hasIntegral_pow (a := π * q ^ 2) (by positivity) pc
  have J := integrable_finsetSum (range 5) fun m _ => (I m).const_mul (π ^ m / m.factorial * ∫ b, φ b * (‖v‖ ^ 2 - ‖b - v‖ ^ 2) ^ m)
  simp only [e]
  refine ⟨iR.add J, ?_, ?_⟩
  · have N := integrable_finsetSum (range 5) fun m _ => (I m).const_mul (π ^ m / m.factorial * (|μ m| * (q ^ 2) ^ (m - (t.toNat + 1))))
    refine (integral_mono (iR.add J).norm (iR.norm.add N) fun τ => norm_add_le_of_le le_rfl (norm_sum_le_of_le _ fun m l => ?_)).trans ?_
    · grw [M v m l, norm_mul, norm_mul, norm_mul (μ m), norm_eq_abs (μ m), norm_of_nonneg, norm_of_nonneg, norm_of_nonneg, lv] <;> positivity
    rw [integral_add' iR.norm N, integral_finsetSum _ fun m _ => (I m).const_mul _, add_div]
    simp only [integral_const_mul, val]
    refine add_le_add le ?_
    cases t <;> simp [sum_range_succ, μ, Nat.factorial] <;> field_simp <;> nlinarith
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_integral_le_integral_norm R).trans le)
  rw [integral_add iR J, integral_finsetSum _ fun m _ => (I m).const_mul _, add_sub_assoc, add_eq_left, sub_eq_zero]
  simp +contextual only [integral_const_mul, val, M v]
  cases t <;> simp [sum_range_succ, μ, Nat.factorial, zonal] <;> field_simp <;> ring

theorem summable_gaussian : Summable fun t : Atom 1 => (‖(t 0 : ℂ)‖ ^ 4)⁻¹ := by
  refine ((EisensteinSeries.summable_one_div_norm_rpow (k := 4) (by norm_num)).comp_injective (i := fun t : Atom 1 => ![(t 0).re, (t 0).im])
    fun a b e => by simpa [funext_iff, Zsqrtd.ext_iff] using e).of_nonneg_of_le (fun _ => by positivity) fun t => ?_
  obtain z | ne := eq_or_ne (t 0) 0
  · simp [z]
  rw [Function.comp_apply, rpow_neg (norm_nonneg _), rpow_ofNat]
  have : 0 < ‖![(t 0).re, (t 0).im]‖ := by simpa [Zsqrtd.ext_iff] using ne
  gcongr
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simpa [Int.norm_eq_abs] using Complex.abs_re_le_norm (t 0)
  · simpa [Int.norm_eq_abs] using Complex.abs_im_le_norm (t 0)

theorem exists_zonal (t : Bool) (pε : 0 < ε) : ∃ (φ : Vec 1 → ℝ) (a b : ℝ), Bump φ ∧ ∫ v, φ v = 0 ∧ ∀ x : Point 1, x.2.1 0 ≠ 0 →
    4⁻¹ ≤ ‖x.1 0 0‖ ^ 2 + ‖x.2.1 0 * x.2.2 0‖ ^ 2 →
    |zonal t (‖x.1 0 0‖ ^ 2) (‖x.2.1 0 * x.2.2 0‖ ^ 2) - (a * cellGreen 1 0 φ x + b)| ≤ ε := by
  classical
  have one {s : Atom 1} (ne : s ≠ 0) : 1 ≤ ‖(s 0 : ℂ)‖ := by
    rw [Complex.norm_def, one_le_sqrt, ← GaussianInt.intCast_real_norm]
    exact_mod_cast GaussianInt.norm_pos.2 (by simpa [funext_iff] using ne)
  obtain ⟨Y, hY⟩ := summable_gaussian
  obtain ⟨Z, hZ⟩ : Summable fun s : Atom 1 => (‖(s 0 : ℂ)‖ ^ (2 * t.toNat + 4))⁻¹ := summable_gaussian.of_nonneg_of_le (fun _ => by positivity) fun s => by
    obtain rfl | ne := eq_or_ne s 0
    · simp
    have := one ne; gcongr; simp
  have pY : 0 < Y := lt_of_lt_of_le (by simp) (le_hasSum hY 1 fun _ _ => by positivity)
  have pZ : 0 < Z := lt_of_lt_of_le (by simp) (le_hasSum hZ 1 fun _ _ => by positivity)
  obtain ⟨δ, pδ, rfl⟩ : ∃ δ > 0, ε = 2 * π / Z * (δ * 16 * Y) := ⟨ε / (2 * π / Z * 16 * Y), by positivity, by field_simp⟩
  obtain ⟨η, φ, K, h, zero, H⟩ := exists_share t pδ
  refine ⟨fun v => φ (v 0), 2 * π / Z, -(2 * π / Z * ∫ τ, share φ 0 0 (exp (-2 * τ))), ⟨h.1.comp (by fun_prop),
    h.compact.comp_homeomorph (.funUnique (Fin 1) ℂ)⟩, ((volume_preserving_funUnique (Fin 1) ℂ).integral_comp' φ).trans zero, fun x ne big => ?_⟩
  obtain ⟨q, lq, eq⟩ : ∃ q ≥ 2⁻¹, q ^ 2 = ‖x.1 0 0‖ ^ 2 + ‖x.2.1 0 * x.2.2 0‖ ^ 2 := ⟨√_, le_sqrt_of_sq_le (by linarith), sq_sqrt (by positivity)⟩
  have pq : 0 < q := by linarith
  have pc : 0 < (‖x.2.1 0‖ ^ 2)⁻¹ := by positivity
  have atom {s : Atom 1} (n : s ≠ 0) := H (v := x.1 0 0 * s 0) (q := q * ‖(s 0 : ℂ)‖) pc
    (by rw [norm_mul]; gcongr; exact (abs_le_of_sq_le_sq' (by rw [eq]; simp; positivity) pq.le).2) (by nlinarith [one n])
  have e (s : Atom 1) : (q * ‖(s 0 : ℂ)‖) ^ 2 - ‖x.1 0 0 * s 0‖ ^ 2 = ‖x.2.1 0 * x.2.2 0 * s 0‖ ^ 2 := by simp only [norm_mul, mul_pow, eq]; ring
  simp only [e, ← atomTerm_eq φ ne] at atom
  have at0 : atomTerm (fun v => φ (v 0)) x 0 = fun τ => share φ 0 0 ((‖x.2.1 0‖ ^ 2)⁻¹ * exp (-2 * τ)) := by ext; simp [atomTerm_eq φ ne]
  have : Countable GaussianInt := Function.Injective.countable (f := fun z => (z.re, z.im)) fun _ _ => by simp [Zsqrtd.ext_iff]
  have S := hasSum_integral_of_summable_integral_norm (F := atomTerm (fun v => φ (v 0)) x) (μ := volume)
    (fun s => if n : s = 0 then n ▸ at0 ▸ h.integrable_zero pc else (atom n).1)
    ((summable_gaussian.mul_left (K / q ^ 4)).of_norm_bounded_eventually ((Filter.eventually_cofinite_ne 0).mono fun s n => by
      grw [norm_of_nonneg (by positivity), (atom n).2.1]; exact le_of_eq (by ring)))
  have c0 : ∫ τ, atomTerm (fun v => φ (v 0)) x 0 τ = ∫ τ, share φ 0 0 (exp (-2 * τ)) := by
    rw [at0, ← integral_add_left_eq_self (fun τ => share φ 0 0 (exp (-2 * τ))) (log (‖x.2.1 0‖ ^ 2)⁻¹ / -2)]
    simp only [mul_add, exp_add, mul_div_cancel₀ _ (show (-2 : ℝ) ≠ 0 by simp), exp_log pc]
  have := ((S.sub (hasSum_ite_eq 0 (∫ τ, atomTerm (fun v => φ (v 0)) x 0 τ))).sub
    (hZ.mul_left (zonal t (‖x.1 0 0‖ ^ 2) (‖x.2.1 0 * x.2.2 0‖ ^ 2) / (2 * π)))).norm_le_of_bounded (hY.mul_left (δ * 16)) fun s => ?_
  · grw [← this, ← norm_smul_of_nonneg (by positivity), ← abs_neg, c0]
    refine le_of_eq (congrArg abs ?_)
    obtain ⟨r, pr, l⟩ := h.inner
    have : φ 0 = 0 := by_contra fun n => pr.not_ge (by simpa using l 0 n)
    simp only [cellGreen, cellIntegrand, cellBall, zero_add, one_smul, Pi.zero_apply, this, ite_self, sub_zero, smul_eq_mul]; field_simp; ring
  obtain rfl | n := eq_or_ne s 0
  · simp
  have o := one n
  refine le_of_eq_of_le (congrArg _ ?_) ((atom n).2.2.trans (le_of_le_of_eq (b := δ / (2⁻¹ * ‖(s 0 : ℂ)‖) ^ 4) (by gcongr) (by ring)))
  rw [ite_eq_right n, sub_zero, norm_mul _ (s 0 : ℂ), norm_mul _ (s 0 : ℂ)]
  have : 0 < ‖x.1 0 0‖ ^ 2 + ‖x.2.1 0 * x.2.2 0‖ ^ 2 := by linarith
  congr 1
  cases t <;> simp only [zonal, Bool.toNat_true, Bool.toNat_false] <;> field_simp

end FormsAsCovers.Infinity.Patch

import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.ZonalHarmonics
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

namespace FormsAsCovers.Infinity.Phase
open MeasureTheory Real Finset Patch
open scoped ContDiff ComplexConjugate

structure IsAnnularBump (ε : ℝ) (φ : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  outer {b} : φ b ≠ 0 → ‖b‖ ≤ ε
  inner : ∃ r > 0, ∀ b, φ b ≠ 0 → r ≤ ‖b‖

variable {ε c : ℝ} {φ : ℂ → ℝ}

theorem IsAnnularBump.compact (h : IsAnnularBump ε φ) : HasCompactSupport φ :=
  .intro (isCompact_closedBall 0 ε) fun _ m => by_contra fun ne => m (by simpa using h.outer ne)

theorem IsAnnularBump.integrable (h : IsAnnularBump ε φ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} (c : Continuous f) : Integrable fun b => φ b • f b :=
  (h.smooth.continuous.smul c).integrable_of_hasCompactSupport h.compact.smul_right

theorem IsAnnularBump.expand (h : IsAnnularBump ε φ) (pε : 0 < ε) {v : ℂ} {q c : ℝ} (pc : 0 < c) (lv : ‖v‖ ≤ q) (lε : 6 * ε ≤ q) :
    ∃ R : ℝ → ℝ, Integrable R ∧ ∫ τ, ‖R τ‖ ≤ 933120 / π * (∫ b, |φ b|) * ε ^ 5 / q ^ 7 ∧
      ∀ τ, share φ v (q ^ 2 - ‖v‖ ^ 2) (c * exp (-2 * τ)) = R τ + ∑ m ∈ range 5, (π ^ m / m.factorial * ∫ b, φ b * (‖v‖ ^ 2 - ‖b - v‖ ^ 2) ^ m) *
        ((c * exp (-2 * τ)) ^ (m + 1) * exp (-(π * q ^ 2 * (c * exp (-2 * τ))))) := by
  have pq : 0 < q := by linarith
  obtain ⟨i, e⟩ := hasIntegral_pow (a := π * q ^ 2 / 2) (by positivity) pc 5
  let R (l : ℝ) := share φ v (q ^ 2 - ‖v‖ ^ 2) l -
    ∑ m ∈ range 5, (π ^ m / m.factorial * ∫ b, φ b * (‖v‖ ^ 2 - ‖b - v‖ ^ 2) ^ m) * (l ^ (m + 1) * exp (-(π * q ^ 2 * l)))
  have cφ := h.1.continuous
  have cont : Continuous R := .sub (continuousOn_univ.1 (continuousOn_integral_of_compact_support h.compact (by fun_prop)
    fun _ _ _ m => by simp [image_eq_zero_of_notMem_tsupport m])) (by fun_prop)
  have le {l : ℝ} (pl : 0 < l) : ‖R l‖ ≤ (∫ b, |φ b|) * (π * (3 * ε * q)) ^ 5 * (l ^ (5 + 1) * exp (-(π * q ^ 2 / 2 * l))) := by
    have : R l = ∫ b, φ b * (l * exp (-(π * q ^ 2 * l)) * (exp (π * l * (‖v‖ ^ 2 - ‖b - v‖ ^ 2)) -
        ∑ m ∈ range 5, (π * l * (‖v‖ ^ 2 - ‖b - v‖ ^ 2)) ^ m / m.factorial)) := by
      have I (m : ℕ) (x y : ℝ) : Integrable fun b => x * (φ b * (‖v‖ ^ 2 - ‖b - v‖ ^ 2) ^ m) * y :=
        ((h.integrable (E := ℝ) (by fun_prop)).const_mul x).mul_const y
      simp only [R, share, ← integral_const_mul, ← integral_mul_const]
      rw [← integral_finsetSum _ fun _ _ => I .., ← integral_sub (by exact h.integrable (E := ℝ) (by fun_prop)) (integrable_finsetSum _ fun _ _ => I ..)]
      congr with b
      rw [mul_sub (l * _), mul_sub (φ b), mul_assoc l, ← exp_add, mul_sum, mul_sum]
      exact congrArg₂ _ (by ring_nf) (sum_congr rfl fun m _ => by simp only [mul_pow]; ring)
    rw [this, mul_assoc (∫ b, |φ b|), ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((cφ.integrable_of_hasCompactSupport h.compact).abs.mul_const _) (.of_forall fun b => ?_)
    obtain z | ne := eq_or_ne (φ b) 0
    · simp [z]
    have y : |π * l * (‖v‖ ^ 2 - ‖b - v‖ ^ 2)| ≤ π * l * (3 * ε * q) := by
      have d : |‖v‖ - ‖b - v‖| ≤ ε := by simpa [norm_sub_rev] using (abs_norm_sub_norm_le v (v - b)).trans (by simpa using h.outer ne)
      rw [abs_mul, abs_of_pos (by positivity), sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
      gcongr _ * ?_; grw [d]; nlinarith [abs_le.1 d]
    generalize π * l * (‖v‖ ^ 2 - ‖b - v‖ ^ 2) = x at y
    have T : ‖exp x - ∑ m ∈ range 5, x ^ m / m.factorial‖ ≤ ‖x‖ ^ 5 * exp ‖x‖ := mod_cast Complex.norm_exp_sub_sum_le_norm_mul_exp x 5
    have y' : |x| ≤ π * q ^ 2 / 2 * l := y.trans (by nlinarith [show 0 < π * l * q by positivity])
    calc _ ≤ |φ b| * (l * exp (-(π * q ^ 2 * l)) * ((π * l * (3 * ε * q)) ^ 5 * exp (π * q ^ 2 / 2 * l))) := by
          grw [norm_mul, norm_mul, T, norm_of_nonneg (r := l * _) (by positivity), norm_eq_abs, norm_eq_abs]; gcongr
      _ = _ := by rw [show -(π * q ^ 2 / 2 * l) = -(π * q ^ 2 * l) + π * q ^ 2 / 2 * l by ring, exp_add]; ring
  replace le (τ : ℝ) := le (mul_pos pc (exp_pos (-2 * τ)))
  have I : Integrable fun τ => R (c * exp (-2 * τ)) := (i.const_mul _).mono' (by fun_prop) (.of_forall le)
  refine ⟨_, I, (integral_mono I.norm (i.const_mul _) le).trans_eq ?_, fun τ => (sub_add_cancel ..).symm⟩
  rw [integral_const_mul, e]; norm_num [Nat.factorial]; field_simp; ring

theorem IsAnnularBump.integrable_zero (h : IsAnnularBump ε φ) (pc : 0 < c) : Integrable fun τ => share φ 0 0 (c * exp (-2 * τ)) := by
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

theorem integral_monomial (h : IsRadialAnnularBump ε φ) (v : ℂ) (m a c : ℕ) (l : m = 0 ∨ c + m ≤ a) :
    ∫ b, φ b • (b ^ a * conj b ^ c * (v * conj v - (b - v) * conj (b - v)) ^ m) = v ^ m * if a = c + m then (moment φ a : ℂ) else 0 := by
  induction m generalizing a c with
  | zero =>
    simp only [pow_zero, mul_one, one_mul, add_zero]
    split_ifs with e
    · simp [moment, ← integral_complex_ofReal, ← e, ← mul_pow, Complex.mul_conj']
    have ne : (a : ℂ) - c ≠ 0 := sub_ne_zero.2 (mod_cast e)
    let u := Circle.exp (π / (a - c))
    have : (u : ℂ) ^ a * conj (u : ℂ) ^ c = -1 := by
      simp only [u, Circle.coe_exp, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
      congr 1; simp; field_simp; ring
    refine self_eq_neg.1 (((rotation u).measurePreserving.integral_comp (rotation u).toHomeomorph.measurableEmbedding _).symm.trans ?_)
    rw [← integral_neg]; congr with b
    rw [h.radial ((rotation u).norm_map b), rotation_apply, map_mul, mul_pow, mul_pow, mul_mul_mul_comm, this]; simp
  | succ m ih =>
    have I (a c : ℕ) : Integrable fun b => φ b • (b ^ a * conj b ^ c * (v * conj v - (b - v) * conj (b - v)) ^ m) := h.integrable (by fun_prop)
    have := integral_sub' (((I a (c + 1)).const_mul v).add ((I (a + 1) c).const_mul (conj v))) (I (a + 1) (c + 1))
    rw [integral_add' ((I ..).const_mul _) ((I ..).const_mul _), integral_const_mul, integral_const_mul, ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega)] at this
    refine Eq.trans (integral_congr_ae (.of_forall fun b => ?_)) (this.trans ?_)
    · simp only [Pi.sub_apply, Pi.add_apply, Complex.real_smul, pow_succ, map_sub]; ring
    · split_ifs <;> first | omega | ring

noncomputable def sectorialHarmonic (γ w : ℂ) (N : ℝ) : ℝ := (γ * w ^ 4).re / N ^ 5

theorem exists_atom (γ : ℂ) (pε : 0 < ε) : ∃ η φ K, IsAnnularBump η φ ∧ ∫ b, φ b = 0 ∧ ∀ {v : ℂ} {q c : ℝ}, 0 < c → ‖v‖ ≤ q → 2⁻¹ ≤ q →
    let f (τ : ℝ) := share φ v (q ^ 2 - ‖v‖ ^ 2) (c * exp (-2 * τ))
    Integrable f ∧ ∫ τ, ‖f τ‖ ≤ K / q ^ 4 ∧ ‖(∫ τ, f τ) - sectorialHarmonic γ v (q ^ 2) / (2 * π)‖ ≤ ε / q ^ 4 := by
  obtain ⟨χ, hχ, z⟩ := exists_isRadialAnnularBump ∅
  have ne : moment χ 4 ≠ 0 := by simp [z]
  obtain ⟨η, pη, l₁, l₂⟩ : ∃ η > 0, η ≤ 12⁻¹ ∧ 933120 / π * (‖γ‖ * moment (|χ ·|) 2 / |moment χ 4|) * 8 * η ≤ ε :=
    ((eventually_le_nhds (by simp)).and ((Continuous.tendsto (by fun_prop) 0).eventually_le_const (by simpa))).exists_gt
  obtain ⟨ψ, hψ, one, size⟩ : ∃ ψ, IsRadialAnnularBump η ψ ∧ moment ψ 4 = 1 ∧ 933120 / π * (‖γ‖ * moment (|ψ ·|) 2) * η ^ 5 ≤ ε / 8 := by
    refine ⟨_, by simpa only [mul_one] using hχ.scale pη ((η ^ 2) ^ 5 * moment χ 4)⁻¹, by rw [moment_scale _ pη]; field_simp; ring, ?_⟩
    simp only [abs_mul, moment_scale (|χ ·|) pη]
    grw [← l₂, abs_inv, abs_mul, abs_of_pos (pow_pos (pow_pos pη 2) _)]
    exact le_of_eq (by field_simp; ring)
  have h : IsAnnularBump η fun b => ψ b * (γ * b ^ 4).re := ⟨hψ.1.mul (Complex.reCLM.contDiff.comp (f := fun b : ℂ => γ * b ^ 4) (by fun_prop)), fun ne => hψ.outer (left_ne_zero_of_mul ne),
    hψ.inner.imp fun _ => .imp_right fun l b ne => l b (left_ne_zero_of_mul ne)⟩
  have mass : ∫ b, |ψ b * (γ * b ^ 4).re| ≤ ‖γ‖ * moment (|ψ ·|) 2 := by
    rw [moment, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (.const_mul ?_ _) (.of_forall fun b => ?_)
    · exact (hψ.1.continuous.abs.mul (by fun_prop)).integrable_of_hasCompactSupport hψ.compact.abs.mul_right
    · dsimp only; grw [abs_mul, Complex.abs_re_le_norm, norm_mul, norm_pow]; exact le_of_eq (by ring)
  have M (v : ℂ) (m) (l : m ≤ 4) : ∫ b, ψ b * (γ * b ^ 4).re * (‖v‖ ^ 2 - ‖b - v‖ ^ 2) ^ m = if m = 4 then (γ * v ^ 4).re else 0 := by
    have := integral_re ((hψ.integrable (f := fun b => b ^ 4 * conj b ^ 0 * (v * conj v - (b - v) * conj (b - v)) ^ m) (by fun_prop)).const_mul γ)
    rw [integral_const_mul, integral_monomial hψ v m 4 0 (by omega), one] at this
    refine Eq.trans (integral_congr_ae (.of_forall fun b => ?_)) (this.trans (by by_cases e : m = 4 <;> simp [e, eq_comm (a := 4)]))
    simp only [Complex.mul_conj', RCLike.re_to_complex]
    rw [← Complex.re_ofReal_mul, ← Complex.re_mul_ofReal, Complex.real_smul]; congr 1; push_cast; ring
  refine ⟨η, _, ε + 2 * ‖γ‖ / π, h, by simpa only [pow_zero, mul_one, Nat.reduceEqDiff, ite_false] using M 0 0 (by simp), fun {v q c} pc lv lq => ?_⟩
  have pq : 0 < q := by linarith
  obtain ⟨R, iR, le, e⟩ := h.expand pη pc lv (by linarith)
  replace le : ∫ τ, ‖R τ‖ ≤ ε / q ^ 4 := by
    grw [le, mass, size, show q ^ 7 = q ^ 3 * q ^ 4 by ring, ← pow_le_pow_left₀ (by simp) lq 3]; exact le_of_eq (by ring)
  replace e (τ) := (e τ).trans (congrArg _ (sum_eq_single_of_mem 4 (by simp) fun m l ne => by rw [M v m (mem_range_succ_iff.1 l)]; simp [ne]))
  obtain ⟨I, val⟩ := hasIntegral_pow (a := π * q ^ 2) (by positivity) pc 4
  simp only [e, M v 4 le_rfl, ite_true, sectorialHarmonic]
  have top : ‖(γ * v ^ 4).re‖ ≤ ‖γ‖ * q ^ 4 := by grw [norm_eq_abs, Complex.abs_re_le_norm, norm_mul, norm_pow, lv]
  generalize (γ * v ^ 4).re = r at top
  refine ⟨iR.add (I.const_mul _), ?_, ?_⟩
  · have N := I.const_mul (π ^ 4 / (4 : ℕ).factorial * (‖γ‖ * q ^ 4))
    refine (integral_mono (iR.add (I.const_mul _)).norm (iR.norm.add N) fun τ => norm_add_le_of_le le_rfl ?_).trans ?_
    · grw [norm_mul, norm_mul, top, norm_of_nonneg, norm_of_nonneg] <;> positivity
    rw [integral_add' iR.norm N, integral_const_mul, val, add_div]
    refine add_le_add le ?_
    simp only [mul_pow, Nat.reduceAdd]; field_simp; nlinarith [mul_nonneg (norm_nonneg γ) (show 0 ≤ 4 * q ^ 2 - 1 by nlinarith)]
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_integral_le_integral_norm R).trans le)
  rw [integral_add iR (I.const_mul _), integral_const_mul, val, add_sub_assoc, add_eq_left, sub_eq_zero]
  field_simp; ring

theorem exists_hecke : ∃ Z ≠ 0, HasSum (fun t : Atom 1 => (‖(t 0 : ℂ)‖ ^ 10)⁻¹ • (t 0 : ℂ) ^ 4) Z := by
  let e : ℤ × ℤ ≃ Atom 1 := ⟨fun p _ => ⟨p.1, p.2⟩, fun t => ((t 0).re, (t 0).im), fun _ => rfl, fun _ => funext (Fin.forall_fin_one.2 rfl)⟩
  obtain ⟨Z, h⟩ : Summable fun t : Atom 1 => (‖(t 0 : ℂ)‖ ^ 10)⁻¹ • (t 0 : ℂ) ^ 4 := summable_gaussian.of_norm_bounded fun t => by
    obtain z | ne := eq_or_ne (t 0) 0
    · simp [z]
    have : 1 ≤ ‖(t 0 : ℂ)‖ := by rw [Complex.norm_def, one_le_sqrt, ← GaussianInt.intCast_real_norm]; exact_mod_cast GaussianInt.norm_pos.2 ne
    simp only [norm_smul, norm_inv, norm_pow, norm_norm]; field_simp; nlinarith
  refine ⟨Z, fun z => ?_, h⟩
  let f (a : ℤ) : ℝ := ((a : ℝ) ^ 2)⁻¹ + if a = 0 then 1 else 0
  have pos : 0 ≤ f := fun a => by simp only [f, Pi.zero_apply]; positivity
  have s : HasSum f _ := (HasSum.of_nat_of_neg (f := fun a : ℤ => ((a : ℝ) ^ 2)⁻¹) (g := π ^ 2 / 6) (g' := π ^ 2 / 6)
    (by simpa using hasSum_zeta_two) (by simpa using hasSum_zeta_two)).add (hasSum_ite_eq 0 1)
  let U : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}
  have u : HasSum (fun p => if p ∈ U then (1 : ℝ) else 0) 4 := by
    convert hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := U) (f := fun p => if p ∈ U then (1 : ℝ) else 0) (by simp)
    simp [show #U = 4 from rfl]
  have := hasSum_le (fun p => ?_) (u.sub ((s.mul s (s.summable.mul_of_nonneg s.summable pos pos)).div_const 8)) (Complex.hasSum_re (e.hasSum_iff.2 h))
  · have l : π ^ 2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
    simp [z] at this; nlinarith [sq_nonneg π]
  obtain ⟨a, b⟩ := p
  by_cases m : (a, b) ∈ U
  · refine (sub_le_self _ (div_nonneg (mul_nonneg (pos a) (pos b)) (by simp))).trans ?_
    rw [ite_eq_left m]
    simp only [U, mem_insert, mem_singleton] at m
    obtain m | m | m | m := m <;> simp [m, e, GaussianInt.toComplex_def', pow_succ]
  rw [ite_eq_right m, zero_sub]
  refine neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans ?_)
  have N : ‖(e (a, b) 0 : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by rw [Complex.sq_norm]; simp [e, Complex.normSq_apply, sq]
  simp only [Function.comp_apply, norm_smul, norm_inv, norm_pow, norm_norm]
  rw [show ∀ x : ℝ, (x ^ 10)⁻¹ * x ^ 4 = ((x ^ 2) ^ 3)⁻¹ from fun x => by by_cases z : x = 0; simp [z]; field_simp, N]
  have axis {a : ℤ} (z : a ≠ 0) (h : a ≠ 1 ∧ a ≠ -1) : (((a : ℝ) ^ 2) ^ 3)⁻¹ ≤ ((a : ℝ) ^ 2)⁻¹ / 8 := by
    have : (4 : ℝ) ≤ a ^ 2 := mod_cast (show 4 ≤ a ^ 2 by obtain l | l := (by omega : a ≤ -2 ∨ 2 ≤ a) <;> nlinarith)
    generalize (a : ℝ) ^ 2 = x at this
    field_simp; nlinarith
  obtain rfl | x := eq_or_ne a 0 <;> obtain rfl | y := eq_or_ne b 0
  · simp [f]
  · simpa [f, y] using axis y (by simpa [U] using m)
  · simpa [f, x] using axis x (by simpa [U] using m)
  simp only [f, x, y, ite_false, add_zero]
  replace x : (1 : ℝ) ≤ a ^ 2 := mod_cast sq_pos_iff.2 x
  replace y : (1 : ℝ) ≤ b ^ 2 := mod_cast sq_pos_iff.2 y
  generalize (a : ℝ) ^ 2 = A, (b : ℝ) ^ 2 = B at x y
  field_simp; nlinarith [sq_nonneg (A - B), mul_nonneg (sq_nonneg (A + B)) (show 0 ≤ A + B - 2 by linarith)]

theorem exists_sectorialHarmonic (γ : ℂ) (pε : 0 < ε) : ∃ (φ : Vec 1 → ℝ) (a b : ℝ), Bump φ ∧ ∫ v, φ v = 0 ∧ ∀ x : Point 1, x.2.1 0 ≠ 0 →
    4⁻¹ ≤ ‖x.1 0 0‖ ^ 2 + ‖x.2.1 0 * x.2.2 0‖ ^ 2 →
    |sectorialHarmonic γ (x.1 0 0) (‖x.1 0 0‖ ^ 2 + ‖x.2.1 0 * x.2.2 0‖ ^ 2) - (a * cellGreen 1 0 φ x + b)| ≤ ε := by
  classical
  have one {s : Atom 1} (ne : s ≠ 0) : 1 ≤ ‖(s 0 : ℂ)‖ := by
    rw [Complex.norm_def, one_le_sqrt, ← GaussianInt.intCast_real_norm]
    exact_mod_cast GaussianInt.norm_pos.2 (by simpa [funext_iff] using ne)
  obtain ⟨Y, hY⟩ := summable_gaussian
  obtain ⟨Z, nZ, hZ⟩ := exists_hecke
  have pY : 0 < Y := lt_of_lt_of_le (by simp) (le_hasSum hY 1 fun _ _ => by positivity)
  obtain ⟨δ, pδ, rfl⟩ : ∃ δ > 0, ε = 2 * π * (δ * 16 * Y) := ⟨ε / (2 * π * 16 * Y), by positivity, by field_simp⟩
  obtain ⟨η, φ, K, h, zero, H⟩ := exists_atom (γ / Z) pδ
  refine ⟨fun v => φ (v 0), 2 * π, -(2 * π * ∫ τ, share φ 0 0 (exp (-2 * τ))), ⟨h.1.comp (by fun_prop),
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
  have T := (Complex.hasSum_re (hZ.mul_left (γ / Z * x.1 0 0 ^ 4))).div_const ((q ^ 2) ^ 5 * (2 * π))
  rw [mul_right_comm _ _ Z, div_mul_cancel₀ _ nZ] at T
  have := ((S.sub (hasSum_ite_eq 0 (∫ τ, atomTerm (fun v => φ (v 0)) x 0 τ))).sub T).norm_le_of_bounded (hY.mul_left (δ * 16)) fun s => ?_
  · grw [← this, ← norm_smul_of_nonneg (by positivity), ← abs_neg, c0, ← eq]
    refine le_of_eq (congrArg abs ?_)
    obtain ⟨r, pr, l⟩ := h.inner
    have : φ 0 = 0 := by_contra fun n => pr.not_ge (by simpa using l 0 n)
    simp only [sectorialHarmonic, cellGreen, cellIntegrand, cellBall, zero_add, one_smul, Pi.zero_apply, this, ite_self, sub_zero, smul_eq_mul]; field_simp; ring
  obtain rfl | n := eq_or_ne s 0
  · simp
  have o := one n
  refine le_of_eq_of_le (congrArg _ ?_) ((atom n).2.2.trans (le_of_le_of_eq (b := δ / (2⁻¹ * ‖(s 0 : ℂ)‖) ^ 4) (by gcongr) (by ring)))
  rw [ite_eq_right n, sub_zero, sectorialHarmonic, mul_smul_comm, Complex.smul_re, mul_pow _ (s 0 : ℂ), mul_assoc (γ / Z), smul_eq_mul]
  congr 1
  field_simp

end FormsAsCovers.Infinity.Phase

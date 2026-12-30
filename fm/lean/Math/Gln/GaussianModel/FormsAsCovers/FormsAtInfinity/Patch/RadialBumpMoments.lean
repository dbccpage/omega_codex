import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open MeasureTheory Real Set Finset
open scoped ContDiff ComplexConjugate

structure IsRadialAnnularBump (ε : ℝ) (φ : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  radial {a b} : ‖a‖ = ‖b‖ → φ a = φ b
  outer {b} : φ b ≠ 0 → ‖b‖ ≤ ε
  inner : ∃ r > 0, ∀ b, φ b ≠ 0 → r ≤ ‖b‖

def moment (φ : ℂ → ℝ) (a : ℕ) : ℝ := ∫ b, φ b * (‖b‖ ^ 2) ^ a

variable {ε : ℝ} {φ ψ : ℂ → ℝ}

theorem moment_scale (φ : ℂ → ℝ) {l : ℝ} (p : 0 < l) (c : ℝ) (a : ℕ) :
    moment (fun b => c * φ (l⁻¹ • b)) a = c * (l ^ 2) ^ (a + 1) * moment φ a := by
  have := Measure.integral_comp_inv_smul_of_nonneg volume (fun b => φ b * (‖b‖ ^ 2) ^ a) p.le
  rw [Complex.finrank_real_complex, smul_eq_mul] at this
  rw [pow_succ _ a, ← mul_assoc, mul_assoc _ (l ^ 2), moment, moment, ← this, ← integral_const_mul]
  congr with b
  simp only [norm_smul, norm_inv, norm_of_nonneg p.le, mul_pow, inv_pow]; field_simp

namespace IsRadialAnnularBump

variable (h : IsRadialAnnularBump ε φ)
include h

theorem compact : HasCompactSupport φ := .intro (isCompact_closedBall 0 ε) fun _ m => by_contra fun ne => m (by simpa using h.outer ne)

theorem integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} (c : Continuous f) : Integrable fun b => φ b • f b :=
  (h.smooth.continuous.smul c).integrable_of_hasCompactSupport h.compact.smul_right

theorem scale {l : ℝ} (p : 0 < l) (c : ℝ) : IsRadialAnnularBump (l * ε) fun b => c * φ (l⁻¹ • b) := by
  have e (b : ℂ) : ‖l⁻¹ • b‖ = l⁻¹ * ‖b‖ := norm_smul_of_nonneg (inv_pos.2 p).le _
  obtain ⟨r, pr, k⟩ := h.inner
  exact ⟨contDiff_const.mul (h.1.comp (contDiff_const_smul _)), fun k => congrArg _ (h.radial (by rw [e, e, k])),
    fun ne => (inv_mul_le_iff₀ p).1 (e _ ▸ h.outer (right_ne_zero_of_mul ne)),
    _, mul_pos p pr, fun b ne => (le_inv_mul_iff₀ p).1 (e b ▸ k _ (right_ne_zero_of_mul ne))⟩

theorem integral_dist (v : ℂ) (i : ℕ) :
    ∫ b, φ b * (‖b - v‖ ^ 2) ^ i = ∑ a ∈ range (i + 1), i.choose a ^ 2 * (‖v‖ ^ 2) ^ (i - a) * moment φ a := by
  have mono (a c : ℕ) : ∫ b, φ b • (b ^ a * conj b ^ c) = if a = c then (moment φ a : ℂ) else 0 := by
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
  have e (b : ℂ) : ((φ b * (‖b - v‖ ^ 2) ^ i : ℝ) : ℂ) = ∑ p ∈ range (i + 1) ×ˢ range (i + 1),
      (i.choose p.1 * i.choose p.2 * ((-v) ^ (i - p.1) * conj (-v) ^ (i - p.2))) * φ b • (b ^ p.1 * conj b ^ p.2) := by
    push_cast
    rw [← Complex.mul_conj', sub_eq_add_neg, map_add, mul_pow, add_pow, add_pow, sum_mul_sum, ← sum_product', mul_sum]
    congr! 1; rw [Complex.real_smul]; ring
  rw [← Complex.ofReal_inj, ← integral_complex_ofReal]
  simp only [e]
  rw [integral_finsetSum _ fun _ _ => (h.integrable (by fun_prop)).const_mul _]
  simp only [integral_const_mul, mono, sum_product, Complex.ofReal_sum]
  refine sum_congr rfl fun a m => ?_
  rw [sum_eq_single_of_mem a m fun c _ ne => by simp [ne.symm], ← mul_pow, Complex.mul_conj']; simp [sq]

end IsRadialAnnularBump

theorem exists_isRadialAnnularBump (s : Finset ℕ) : ∃ φ, IsRadialAnnularBump 1 φ ∧ ∀ a, moment φ a = 0 ↔ a ∈ s := by
  induction s using Finset.induction with
  | empty =>
    have supp {b : ℂ} (ne : expNegInvGlue ((‖b‖ ^ 2 - 4⁻¹) * (1 - ‖b‖ ^ 2)) ≠ 0) : 2⁻¹ ≤ ‖b‖ ∧ ‖b‖ ≤ 1 := by
      rw [Ne, expNegInvGlue.zero_iff_nonpos, not_le, mul_pos_iff] at ne
      obtain ⟨_, _⟩ | ⟨_, _⟩ := ne <;> constructor <;> nlinarith [norm_nonneg b]
    have s := contDiff_norm_sq ℝ (E := ℂ) (n := ∞)
    have h : IsRadialAnnularBump 1 fun b => expNegInvGlue ((‖b‖ ^ 2 - 4⁻¹) * (1 - ‖b‖ ^ 2)) :=
      ⟨expNegInvGlue.contDiff.comp ((s.sub contDiff_const).mul (contDiff_const.sub s)), fun e => by simp only [e],
        fun ne => (supp ne).2, _, by simp, fun _ ne => (supp ne).1⟩
    have c := h.1.continuous
    refine ⟨_, h, fun a => iff_of_false (ne_of_gt ?_) (by simp)⟩
    exact integral_pos_of_integrable_nonneg_nonzero (x := 3 / 4) (c.mul (by fun_prop)) (h.integrable (E := ℝ) (by fun_prop))
      (fun _ => mul_nonneg (expNegInvGlue.nonneg _) (by positivity)) (by norm_num)
  | insert i s _ ih =>
    obtain ⟨φ, h, z⟩ := ih
    have k := h.scale (l := 2⁻¹) (by simp) (((2⁻¹ ^ 2) ^ (i + 1))⁻¹)
    have e := moment_scale φ (l := 2⁻¹) (by simp) (((2⁻¹ ^ 2) ^ (i + 1))⁻¹)
    generalize (fun b : ℂ => (((2⁻¹ : ℝ) ^ 2) ^ (i + 1))⁻¹ * φ ((2⁻¹ : ℝ)⁻¹ • b)) = ψ at k e
    obtain ⟨r, pr, hr⟩ := h.inner
    obtain ⟨r', pr', hr'⟩ := k.inner
    refine ⟨fun b => φ b - ψ b, ⟨h.1.sub k.1, fun e => by rw [h.radial e, k.radial e], fun {b} ne => ?_, _, lt_min pr pr', fun b ne => ?_⟩, fun a => ?_⟩
    · have := @h.outer b; have := @k.outer b; grind
    · have := hr b; have := hr' b; grind
    have : moment (fun b => φ b - ψ b) a = moment φ a - moment ψ a := by
      simp only [moment, sub_mul]; exact integral_sub (h.integrable (E := ℝ) (by fun_prop)) (k.integrable (E := ℝ) (by fun_prop))
    rw [this, e, ← one_sub_mul, mul_eq_zero, z, sub_eq_zero, eq_comm, inv_mul_eq_one₀ (by positivity),
      pow_right_inj₀ (by norm_num) (by norm_num)]
    simp [eq_comm]

theorem hasIntegral_pow {a c : ℝ} (pa : 0 < a) (pc : 0 < c) (m : ℕ) :
    Integrable (fun τ => (c * exp (-2 * τ)) ^ (m + 1) * exp (-(a * (c * exp (-2 * τ))))) ∧
      ∫ τ, (c * exp (-2 * τ)) ^ (m + 1) * exp (-(a * (c * exp (-2 * τ)))) = m.factorial / (2 * a ^ (m + 1)) := by
  refine (and_iff_right_of_imp fun e => .of_integral_ne_zero (by rw [e]; positivity)).2 ?_
  have := integral_rpow_mul_exp_neg_mul_Ioi m.cast_add_one_pos pa
  rw [← range_exp, ← image_univ, integral_image_eq_integral_abs_deriv_smul .univ (fun t _ => (hasDerivAt_exp t).hasDerivWithinAt)
    exp_injective.injOn, Measure.restrict_univ, ← integral_add_left_eq_self _ (log c)] at this
  simp only [abs_exp, add_sub_cancel_right, rpow_natCast, smul_eq_mul, ← mul_assoc, ← pow_succ', Gamma_nat_eq_factorial] at this
  simp only [exp_add, exp_log pc] at this
  rw [← Nat.cast_add_one, rpow_natCast] at this
  rw [Measure.integral_comp_mul_left (fun τ => (c * exp τ) ^ (m + 1) * exp (-(a * (c * exp τ)))), this]
  simp; ring

def share (φ : ℂ → ℝ) (v : ℂ) (B l : ℝ) : ℝ := ∫ b, φ b * (l * exp (-(π * (‖b - v‖ ^ 2 + B) * l)))

theorem IsRadialAnnularBump.expand (h : IsRadialAnnularBump ε φ) (pε : 0 < ε) {v : ℂ} {q c : ℝ} (pc : 0 < c) (lv : ‖v‖ ≤ q) (lε : 6 * ε ≤ q) :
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

end FormsAsCovers.Infinity.Patch

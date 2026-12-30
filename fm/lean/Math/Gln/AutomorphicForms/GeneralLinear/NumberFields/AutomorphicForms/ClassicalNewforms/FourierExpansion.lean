import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.FourierSeries

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open Maass.Automorphic
open Maass.Automorphic.Series hiding co
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold Topology

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace Four
variable {κ : ArchimedeanType} {f : ℍ → ℂ}

lemma const {φ : ℝ → ℂ} (h : ∀ x, HasDerivAt φ 0 x) (x : ℝ) : φ x = φ 0 :=
  is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) x 0
lemma first {φ : ℝ → ℂ} {a : ℂ} (h : ∀ x, HasDerivAt φ (a * φ x) x) (h0 : φ 0 = 0) (x : ℝ) : φ x = 0 := by
  have := const (φ := fun x => φ x * exp (-a * x)) (fun x => by
    convert! (h x).mul (((hasDerivAt_id x).ofReal_comp.const_mul (-a)).cexp) using 1
    simp; ring) x
  simpa [h0] using this
lemma second {φ ψ : ℝ → ℂ} {t : ℂ} (h : ∀ x, HasDerivAt φ (ψ x) x) (h' : ∀ x, HasDerivAt ψ (-t ^ 2 * φ x) x) (h0 : φ 0 = 0) (h1 : ψ 0 = 0) (x : ℝ) :
    φ x = 0 := by
  have := first (φ := fun x => ψ x - t * I * φ x) (a := -(t * I)) (fun x => by
    convert (h' x).sub ((h x).const_mul (t * I)) using 1
    linear_combination t ^ 2 * φ x * I_sq) (by simp [h0, h1])
  exact first (a := t * I) (fun x => sub_eq_zero.1 (this x) ▸ h x) h0 x
lemma eq_zero_of_oscillator_equation_of_tendsto_zero {g ψ : ℝ → ℂ} {t : ℝ} (h : ∀ x, HasDerivAt g (ψ x) x) (h' : ∀ x, HasDerivAt ψ (-(t : ℂ) ^ 2 * g x) x) (h0 : Tendsto g atTop (𝓝 0)) (x₀ : ℝ) :
    g x₀ = 0 := by
  have d (x u : ℝ) : g (x + u) + g (x - u) - 2 * g x * Real.cos (t * u) = 0 := by
    refine second (φ := fun u => g (x + u) + g (x - u) - 2 * g x * Real.cos (t * u))
      (ψ := fun u => ψ (x + u) - ψ (x - u) + 2 * g x * t * Real.sin (t * u)) (t := t) (fun u => ?_) (fun u => ?_) (by simp; ring) (by simp) u
    · convert! (((h _).comp_const_add x u).add ((h _).comp_const_sub x u)).sub
        (((hasDerivAt_id u).const_mul t).cos.ofReal_comp.const_mul (2 * g x)) using 1
      simp; ring
    · convert! (((h' _).comp_const_add x u).sub ((h' _).comp_const_sub x u)).add
        (((hasDerivAt_id u).const_mul t).sin.ofReal_comp.const_mul (2 * g x * t)) using 1
      simp; ring
  have a : Tendsto (fun u => x₀ + u) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have l := ((h0.comp a).norm.const_mul 2).add (h0.comp (a.atTop_add_atTop tendsto_id)).norm
  refine norm_le_zero_iff.1 (ge_of_tendsto' (by simpa using l) fun u => ?_)
  have : g x₀ = 2 * g (x₀ + u) * Real.cos (t * u) - g (x₀ + u + u) := by
    have := d (x₀ + u) u
    rw [add_sub_cancel_right] at this; linear_combination this
  rw [this]
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_mul, norm_mul, norm_real, Complex.norm_ofNat]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
lemma eq_zero_of_whittaker_zero_of_bounded {w : ℝ → ℂ} {t C : ℝ} (H : Whittaker (1 / 4 + (t : ℂ) ^ 2) 0 w) (hC : ∀ y, ‖w y‖ ≤ C) {y : ℝ} (hy : 0 < y) : w y = 0 := by
  obtain ⟨v, hv⟩ := H
  have e (x : ℝ) := (((hasDerivAt_id x).const_mul (-(1 / 2))).exp).ofReal_comp
  have p (x : ℝ) := (hv _ x.exp_pos).1.scomp x (Real.hasDerivAt_exp x)
  have q (x : ℝ) := (hv _ x.exp_pos).2.scomp x (Real.hasDerivAt_exp x)
  have := eq_zero_of_oscillator_equation_of_tendsto_zero (g := fun x => Real.exp (-(1 / 2) * x) * w x.exp) (ψ := fun x => Real.exp (-(1 / 2) * x) * (x.exp * v x.exp - w x.exp / 2)) (t := t)
    (fun x => by convert! (e x).mul (p x) using 1; simp; ring)
    (fun x => by
      convert! (e x).mul (((Real.hasDerivAt_exp x).ofReal_comp.mul (q x)).sub ((p x).div_const 2)) using 1
      have := exp_ne_zero x
      simp; field_simp; ring) ?_ y.log
  · simpa [Real.exp_log hy] using this
  · refine squeeze_zero_norm (a := fun x => Real.exp (-(1 / 2) * x) * C) (fun x => ?_) ?_
    · rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr; exact hC _
    · simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (r := -(1 / 2 : ℝ)) (by norm_num))).mul_const C
lemma whittaker_scale {w : ℝ → ℂ} {μ : ℂ} (H : Whittaker μ 1 w) {n : ℤ} (hn : n ≠ 0) : Whittaker μ n fun y => w (|(n : ℝ)| * y) := by
  obtain ⟨v, hv⟩ := H
  have h0 : (0 : ℝ) < |(n : ℝ)| := by positivity
  have h2 : (n : ℂ) ^ 2 = ((|(n : ℝ)| : ℝ) : ℂ) ^ 2 := by exact_mod_cast (sq_abs n).symm
  refine ⟨fun y => |(n : ℝ)| * v (|(n : ℝ)| * y), fun y hy => ?_⟩
  rw [mul_pow, h2]
  generalize |(n : ℝ)| = a at h0
  have d : HasDerivAt (fun y => a * y) a y := by simpa using (hasDerivAt_id y).const_mul a
  refine ⟨(hv _ (mul_pos h0 hy)).1.scomp y d, ?_⟩
  convert! ((hv _ (mul_pos h0 hy)).2.scomp y d).const_mul (a : ℂ) using 1
  have := ofReal_ne_zero.2 h0.ne'
  have := ofReal_ne_zero.2 hy.ne'
  simp; field_simp

lemma summable_exp {y : ℝ} (hy : 0 < y) : Summable fun n : ℤ => Real.exp (-(|(n : ℝ)| * y)) := by
  have := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hy)
  exact .of_nat_of_neg (by simpa using this) (by simpa using this)

lemma ser_maass {t C : ℝ} (H : HasEigenvalue (1 / 4 + (t : ℂ) ^ 2) f) (hC : ∀ z, ‖f z‖ ≤ C) (hp : IsPeriodic f) :
    ∃ c, c 0 = 0 ∧ Ser (.maass t) f c := by
  obtain ⟨-, ⟨B, hB⟩, ⟨y₀, h0, h1⟩, hW, -⟩ := s_bessel (.maass t)
  set W := (ArchimedeanType.maass t).W
  have b (n y) : ‖coeff f n y‖ ≤ C := norm_coeff_le (fun _ => hC _) n
  have B0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hB 1 one_pos)) (Real.exp_pos _)
  have C0 := (norm_nonneg _).trans (b 0 0)
  have z {y : ℝ} (hy : 0 < y) := eq_zero_of_whittaker_zero_of_bounded (H.whittaker hp 0) (b 0) hy
  have e {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) : coeff f n y = coeff f n (y₀ / |(n : ℝ)|) / W y₀ * W (|(n : ℝ)| * y) := by
    have a : (0 : ℝ) < |(n : ℝ)| := by positivity
    have := (H.whittaker hp n).line (whittaker_scale (hW t rfl) hn) hn (fun y _ => b n y) (B := B) (fun y hy => by
      rw [norm_real]
      exact (hB _ (mul_pos a hy)).trans (mul_le_of_le_one_right B0 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos a hy).le)))) hy (div_pos h0 a)
    simp only [mul_div_cancel₀ _ a.ne'] at this
    have := ofReal_ne_zero.2 h1
    field_simp; linear_combination ‹_ * _ = _›
  refine ⟨fun n => if n = 0 then 0 else coeff f n (y₀ / |(n : ℝ)|) / W y₀, by simp, fun x y hy => ?_⟩
  convert hp.hasSum (y := y) (.of_norm_bounded ((summable_exp hy).mul_left (C / |W y₀| * B)) fun n => ?_) x using 1
  · ext n
    by_cases hn : n = 0
    · simp [hn, z hy]
    · simp [hn, e hn hy, W]
  · simp [F, ArchimedeanType.k]
  · by_cases hn : n = 0
    · rw [hn, z hy, norm_zero]; positivity
    · rw [e hn hy, norm_mul, norm_div, norm_real, norm_real, mul_assoc, Real.norm_eq_abs]
      gcongr
      exacts [b _ _, hB _ (by positivity)]

lemma zero_at {w : ℕ} {C : ℝ} (H : IsWeightedBoundedBy (.hol w) f C) : IsZeroAtImInfty f := by
  have t : Tendsto (fun z : ℍ => √z.im ^ (w + 1)) atImInfty atTop :=
    (tendsto_pow_atTop w.succ_ne_zero).comp (Real.tendsto_sqrt_atTop.comp tendsto_comap)
  refine squeeze_zero_norm (fun z => ?_) (t.const_div_atTop C)
  rw [le_div_iff₀ (pow_pos (Real.sqrt_pos.2 z.im_pos) _)]
  exact_mod_cast H z
lemma ser_hol {w : ℕ} {C : ℝ} (H : MDiff f) (hC : IsWeightedBoundedBy (.hol w) f C) (hp : IsPeriodic f) :
    ∃ c, c 0 = 0 ∧ Ser (.hol w) f c ∧ ∀ n > 0, c (-n) = 0 := by
  have s := hasSum_qExpansion one_pos (UpperHalfPlane.periodic_comp_ofComplex hp.2) H (zero_at hC).isBoundedAtImInfty
  have z := tendsto_nhds_unique (tendsto_atImInfty_of_hasSum_qExpansion one_pos s) (zero_at hC)
  generalize qExpansion 1 f = Q at s z
  refine ⟨fun n => Q.coeff n.toNat / (√n.toNat : ℂ) ^ (w + 1), by simp, fun x y hy => ?_, fun n hn => by simp [Int.toNat_of_nonpos (neg_nonpos.2 hn.le)]⟩
  rw [F_pt hy, ← Nat.cast_injective.hasSum_iff]
  · convert (s (pt x y)).mul_left ((√y : ℂ) ^ (ArchimedeanType.hol w).k) using 2 with n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp only [z]; simp
    have := sqrt_ne hn
    have e : Function.Periodic.qParam 1 (pt x y) ^ n = Real.exp (-2 * π * (n * y)) * ex (n * x) := by
      rw [Function.Periodic.qParam, ← exp_nat_mul, ex, ofReal_exp, ← exp_add, coe_pt hy]
      congr 1; push_cast; linear_combination 2 * π * n * y * I_sq
    rw [e, show (ArchimedeanType.hol w).k = ((w + 1 : ℕ) : ℤ) from rfl, zpow_natCast]
    simp only [Function.comp, ArchimedeanType.W, Int.toNat_natCast, Int.cast_natCast, Nat.abs_cast, Real.sqrt_mul (Nat.cast_nonneg n), ofReal_mul, ofReal_pow, mul_pow, smul_eq_mul]
    field_simp
  · intro n hn
    have : n ≤ 0 := le_of_not_gt fun h => hn ⟨n.toNat, Int.toNat_of_nonneg h.le⟩
    simp [Int.toNat_of_nonpos this]

lemma exists_expands (H : f ∈ V κ) (hp : act κ f (up 1) = f) : ∃ c, Expands κ f c ∧ (κ.k ≠ 0 → ∀ n > 0, c (-n) = 0) := by
  have p : IsPeriodic f := ⟨Space.cont κ H, fun z => by simpa [act_up] using congrFun hp z⟩
  obtain ⟨h1, ⟨C, h2⟩, -⟩ := (Space.inV_iff κ).1 H
  obtain ⟨A, -, hA⟩ := bound κ
  cases κ with
  | hol w =>
    obtain ⟨c, a, b, d⟩ := ser_hol h1 h2 p
    exact ⟨c, expands_iff.2 ⟨a, ⟨_, fun n => hA f c C n b a h2⟩, b⟩, fun _ => d⟩
  | maass t =>
    obtain ⟨c, a, b⟩ := ser_maass h1 (C := C) (fun z => by simpa [ArchimedeanType.k] using h2 z) p
    exact ⟨c, expands_iff.2 ⟨a, ⟨_, fun n => hA f c C n b a h2⟩, b⟩, fun h => (h rfl).elim⟩
lemma expands_co (H : f ∈ V κ) (hp : act κ f (up 1) = f) : Expands κ f (co κ f) := by
  obtain ⟨c, h, -⟩ := exists_expands H hp
  rwa [co_eq h]
end Four
open Four

theorem s_four : ∀ κ, St_four κ := fun κ => by
  refine ⟨fun f c H => ⟨co_eq H, shift H, bar H, fun d hd => ⟨dilate H hd, fold H hd⟩⟩, ?_⟩
  obtain ⟨A, -, hA⟩ := bound κ
  refine ⟨A, fun f H hp => ?_⟩
  obtain ⟨c, h, h'⟩ := exists_expands H hp
  rw [co_eq h]
  refine ⟨h, fun C n hC => hA f c C n (expands_iff.1 h).2.2 h.1 hC, fun n hn => ?_⟩
  split_ifs with hk
  · cases κ with
    | hol w => simp only [ArchimedeanType.k] at hk; omega
    | maass t => rw [co_eq (Four.flip h)]
  · exact h' hk n hn

end GeneralLinearForms.ClassicalNewforms

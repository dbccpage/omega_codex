import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreTheta.SigmaFunctions

open Complex Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG
variable {t : ℂ} {s : Fin 4 → ℂ → ℂ} {P η : Fin 2 → ℂ}

theorem fi_int {f : ℂ → ℂ} {p e ε : ℂ} (hε : ε ≠ 0) (h : ∀ z, f (z + p) = ε * exp (e * (z + p / 2)) * f z) (m : ℤ) (z : ℂ) :
    f (z + m * p) = ε ^ m * exp (m * e * (z + m * p / 2)) * f z := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have : z + ((n + 1 : ℤ) : ℂ) * p = z + (n : ℤ) * p + p := by push_cast; ring
    rw [this, h, ih, zpow_add_one₀ hε]
    have : ((n + 1 : ℤ) : ℂ) * e * (z + ((n + 1 : ℤ) : ℂ) * p / 2) = e * (z + (n : ℤ) * p + p / 2) + (n : ℤ) * e * (z + (n : ℤ) * p / 2) := by
      push_cast; ring
    rw [this, exp_add]; ring
  | pred n ih =>
    have h1 := h (z + ((-n - 1 : ℤ) : ℂ) * p)
    have : z + ((-n - 1 : ℤ) : ℂ) * p + p = z + (-n : ℤ) * p := by push_cast; ring
    rw [this, ih] at h1
    have e2 : ((-n : ℤ) : ℂ) * e * (z + (-n : ℤ) * p / 2) = e * (z + (-n - 1 : ℤ) * p + p / 2) + (-n - 1 : ℤ) * e * (z + (-n - 1 : ℤ) * p / 2) := by
      push_cast; ring
    rw [e2, exp_add] at h1
    apply mul_left_cancel₀ (mul_ne_zero hε (exp_ne_zero (e * (z + (-n - 1 : ℤ) * p + p / 2))))
    rw [← h1, zpow_sub_one₀ hε]; field_simp

theorem exists_real_coords_periods (h : LinearIndependent ℝ P) (z : ℂ) : ∃ x y : ℝ, z = x * P 0 + y * P 1 := by
  have := h.span_eq_top_of_card_eq_finrank' (by simp)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (this ▸ Submodule.mem_top (x := z))
  exact ⟨c 0, c 1, by simpa [Fin.sum_univ_two] using hc.symm⟩

theorem eq_const_of_norm_periodic (h : LinearIndependent ℝ P) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : ∀ a z, ‖g (z + 2 * P a)‖ = ‖g z‖) (z : ℂ) : g z = g 0 := by
  apply hg.apply_eq_apply_of_bounded
  have hc : Continuous fun x : ℝ × ℝ => ‖g (x.1 * (2 * P 0) + x.2 * (2 * P 1))‖ := by
    have := hg.continuous; fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := ((0, 0) : ℝ × ℝ)) (b := (1, 1))).image hc).bddAbove
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨w, rfl⟩
  obtain ⟨x, y, hw⟩ := exists_real_coords_periods h (w / 2)
  have p : ∀ a, Function.Periodic (fun z => ‖g z‖) (2 * P a) := hp
  have e : w = (Int.fract x : ℝ) * (2 * P 0) + (Int.fract y : ℝ) * (2 * P 1) + ⌊x⌋ * (2 * P 0) + ⌊y⌋ * (2 * P 1) := by
    simp only [Int.fract]; push_cast; linear_combination 2 * hw
  have := hC ⟨(Int.fract x, Int.fract y), ⟨⟨Int.fract_nonneg _, Int.fract_nonneg _⟩, (Int.fract_lt_one _).le, (Int.fract_lt_one _).le⟩, rfl⟩
  rw [e]
  exact (((p 1).int_mul _ _).trans ((p 0).int_mul _ _)).le.trans this

def IsQuasiPeriodicOfWeight (P η : Fin 2 → ℂ) (k : ℂ) (f : ℂ → ℂ) : Prop := Differentiable ℂ f ∧
  ∀ a, ∃ δ : ℂ, δ ^ 2 = 1 ∧ ∀ z, f (z + P a) = δ * exp (k * η a * (z + P a / 2)) * f z

theorem ne_zero_of_sq_eq_one {ε : ℂ} (h : ε ^ 2 = 1) : ε ≠ 0 := by rintro rfl; simp at h

theorem IsQuasiPeriodicOfWeight.lat {k f} (h : IsQuasiPeriodicOfWeight P η k f) (m n : ℤ) : ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ (∀ z, u z ≠ 0) ∧
    ∀ z, f (z + (m * P 0 + n * P 1)) = u z * f z := by
  obtain ⟨δ, hδ, h0⟩ := h.2 0
  obtain ⟨ε, hε, h1⟩ := h.2 1
  refine ⟨fun z => ε ^ n * exp (n * (k * η 1) * (z + m * P 0 + n * P 1 / 2)) * (δ ^ m * exp (m * (k * η 0) * (z + m * P 0 / 2))),
    by fun_prop, fun z => ?_, fun z => ?_⟩
  · simp [zpow_ne_zero, ne_zero_of_sq_eq_one hδ, ne_zero_of_sq_eq_one hε]
  · rw [← add_assoc, fi_int (ne_zero_of_sq_eq_one hε) h1, fi_int (ne_zero_of_sq_eq_one hδ) h0]; ring

theorem IsQuasiPeriodicOfWeight.const {f} (h : IsQuasiPeriodicOfWeight P η 0 f) (hP : LinearIndependent ℝ P) (z : ℂ) : f z = f 0 := eq_const_of_norm_periodic hP h.1 (fun a z => by
  obtain ⟨δ, hδ, h0⟩ := h.2 a
  rw [two_mul, ← add_assoc, h0, h0]
  congr 1
  simp only [zero_mul, exp_zero]
  linear_combination f z * hδ) z

namespace IsSig
variable (h : IsSig t s P η)
include h

theorem qp (i) : IsQuasiPeriodicOfWeight P η 1 (s i) := ⟨h.an i, fun a => by simpa using h.per i a⟩
theorem s00 : s 0 0 = 0 := by have := h.odd 0; rw [neg_zero] at this; linear_combination this / 2

theorem dens (S : Finset ℂ) {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (e : ∀ z, (∀ w ∈ S, s 0 (z + w) ≠ 0) → f z = g z) (z : ℂ) : f z = g z := by
  have c : (Set.range fun x : S × ℤ × ℤ => x.2.1 * P 0 + x.2.2 * P 1 - x.1).Countable := Set.countable_range _
  refine congrFun (Continuous.ext_on (c.dense_compl ℂ) hf hg fun z hz => e z fun w hw h0 => hz ?_) z
  obtain ⟨m, n, k⟩ := h.zero _ h0
  exact ⟨(⟨w, hw⟩, m, n), by simp [← k]⟩
theorem dens0 {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (e : ∀ z, s 0 z ≠ 0 → f z = g z) (z : ℂ) : f z = g z :=
  h.dens {0} hf hg (fun z hz => e z (by simpa using hz)) z

theorem one_ne (i : Fin 3) {z} (h0 : s 0 z = 0) : s i.succ z ≠ 0 := by
  obtain ⟨m, n, rfl⟩ := h.zero _ h0
  obtain ⟨u, -, hu, e⟩ := (h.qp i.succ).lat m n
  have := e 0
  rw [zero_add, h.one.2] at this
  simp [this, hu]
theorem simple {z} (h0 : s 0 z = 0) : deriv (s 0) z ≠ 0 := fun d => h.one_ne 0 h0 (by simpa [h0, d] using h.sq 0 z)

theorem div {k f} (hf : IsQuasiPeriodicOfWeight P η (k + 1) f) (h0 : f 0 = 0) : ∃ g, IsQuasiPeriodicOfWeight P η k g ∧ ∀ z, f z = g z * s 0 z := by
  classical
  have hz : ∀ z, s 0 z = 0 → f z = 0 := fun z hz => by
    obtain ⟨m, n, rfl⟩ := h.zero _ hz
    obtain ⟨u, -, -, e⟩ := hf.lat m n
    simpa [h0] using e 0
  let g : ℂ → ℂ := fun z => if s 0 z = 0 then deriv f z / deriv (s 0) z else f z / s 0 z
  have e : ∀ z, f z = g z * s 0 z := fun z => by
    by_cases c : s 0 z = 0
    · simp [c, hz z c]
    · simp [g, c]
  have dg : Differentiable ℂ g := fun z => by
    by_cases c : s 0 z = 0
    · have ds : ∀ {u : ℂ → ℂ}, Differentiable ℂ u → DifferentiableAt ℂ (dslope u z) z := fun hu =>
        ((differentiableOn_dslope univ_mem).2 hu.differentiableOn).differentiableAt univ_mem
      have n0 : dslope (s 0) z z ≠ 0 := by rw [dslope_same]; exact h.simple c
      refine ((ds hf.1).div (ds (h.an 0)) n0).congr_of_eventuallyEq ?_
      filter_upwards [(ds (h.an 0)).continuousAt.eventually_ne n0] with w hw
      rcases eq_or_ne w z with rfl | wz
      · simp [g, c]
      · have := sub_ne_zero.2 wz
        simp only [Pi.div_apply, dslope_of_ne _ wz, slope_def_field, c, hz z c, sub_zero] at hw ⊢
        have : s 0 w ≠ 0 := fun k => hw (by simp [k])
        simp only [g, this, if_false]; field_simp
    · refine ((hf.1 z).div (h.an 0 z) c).congr_of_eventuallyEq ?_
      filter_upwards [(h.an 0 z).continuousAt.eventually_ne c] with w hw
      simp [g, hw]
  refine ⟨g, ⟨dg, fun a => ?_⟩, e⟩
  obtain ⟨δ, hδ, h1⟩ := hf.2 a
  obtain ⟨ε, hε, h2⟩ := h.per 0 a
  have := dg.continuous
  refine ⟨δ * ε, by rw [mul_pow, hδ, hε, one_mul], h.dens0 (by fun_prop) (by fun_prop) fun z hz => ?_⟩
  have k1 := h1 z
  rw [e, e z, h2, add_mul, add_mul, exp_add, one_mul] at k1
  apply mul_right_cancel₀ (mul_ne_zero (exp_ne_zero (η a * (z + P a / 2))) hz)
  linear_combination ε * k1 - g (z + P a) * exp (η a * (z + P a / 2)) * s 0 z * hε

theorem liouville_quasiPeriodic_eq_mul_sigma {f} (hf : IsQuasiPeriodicOfWeight P η 1 f) (h0 : f 0 = 0) : ∃ c, ∀ z, f z = c * s 0 z := by
  obtain ⟨g, hg, e⟩ := h.div (k := 0) (by simpa using hf) h0
  exact ⟨g 0, fun z => by rw [e, hg.const h.ind]⟩

theorem liouville_second_form {f} (hf : IsQuasiPeriodicOfWeight P η 2 f) (h0 : f 0 = 0) (h1 : HasDerivAt f 0 0) {w} (hw : s 0 w ≠ 0) (h2 : f w = 0) (z) : f z = 0 := by
  obtain ⟨g, hg, e⟩ := h.div (k := 1) (by rwa [one_add_one_eq_two]) h0
  have := ((hg.1 0).hasDerivAt.mul (h.an 0 0).hasDerivAt).unique (by rwa [show f = g * s 0 from funext e] at h1)
  obtain ⟨c, hc⟩ := h.liouville_quasiPeriodic_eq_mul_sigma hg (by simpa [h.s00, h.one.1] using this)
  rw [e, hc] at h2 ⊢
  simp_all

theorem lat (i) (m n : ℤ) : ∃ ε : ℂ, ε ^ 2 = 1 ∧ (2 ∣ m → 2 ∣ n → ε = 1) ∧ ∀ z, s i (z + (m * P 0 + n * P 1)) =
    ε * exp ((m * η 0 + n * η 1) * (z + (m * P 0 + n * P 1) / 2)) * s i z := by
  obtain ⟨δ, hδ, h0⟩ := h.per i 0
  obtain ⟨ε, hε, h1⟩ := h.per i 1
  have sq : ∀ {x : ℂ} (k : ℤ), x ^ 2 = 1 → x ^ (2 * k) = 1 := fun k hx => by
    rw [zpow_mul, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, hx, one_zpow]
  have sq' : ∀ {x : ℂ} (k : ℤ), x ^ 2 = 1 → (x ^ k) ^ 2 = 1 := fun k hx => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]; exact sq k hx
  refine ⟨δ ^ m * ε ^ n * (-1) ^ (-(m * n)), by rw [mul_pow, mul_pow, sq' _ hδ, sq' _ hε, sq' _ (by ring)]; ring, ?_, fun z => ?_⟩
  · rintro ⟨a, rfl⟩ ⟨b, rfl⟩
    rw [sq _ hδ, sq _ hε, mul_assoc 2, ← mul_neg, sq _ (by ring)]; ring
  · rw [← add_assoc, fi_int (ne_zero_of_sq_eq_one hε) h1, fi_int (ne_zero_of_sq_eq_one hδ) h0, ← exp_pi_mul_I, ← exp_int_mul]
    have : exp (n * η 1 * (z + m * P 0 + n * P 1 / 2)) * exp (m * η 0 * (z + m * P 0 / 2)) =
        exp ((-(m * n) : ℤ) * (Real.pi * I)) * exp ((m * η 0 + n * η 1) * (z + (m * P 0 + n * P 1) / 2)) := by
      rw [← exp_add, ← exp_add]; congr 1; push_cast; linear_combination (-(m * n) / 2) * h.leg
    linear_combination δ ^ m * ε ^ n * s i z * this

theorem ex_zero (v : Fin 4 → ℂ) : ∃ z, ∑ i, v i * s i z = 0 := by
  by_contra! c
  have two : ∀ a, ∃ u : ℂ → ℂ, ∀ i z, u z ≠ 0 ∧ s i (z + 2 * P a) = u z * s i z := fun a =>
    ⟨fun z => exp (η a * (z + P a + P a / 2)) * exp (η a * (z + P a / 2)), fun i z => ⟨by simp, by
      obtain ⟨ε, hε, e⟩ := h.per i a
      rw [two_mul, ← add_assoc, e, e]
      linear_combination exp (η a * (z + P a + P a / 2)) * exp (η a * (z + P a / 2)) * s i z * hε⟩⟩
  have an := h.an
  have := eq_const_of_norm_periodic h.ind (g := fun z => s 0 z / ∑ i, v i * s i z) ((h.an 0).div (by fun_prop) c) fun a z => by
    obtain ⟨u, hu⟩ := two a
    simp only [fun i => (hu i z).2, mul_left_comm _ (u z), ← Finset.mul_sum, mul_div_mul_left _ _ (hu 0 z).1]
  have k : s 0 = 0 := funext fun z => by simpa [h.s00, c z] using this z
  simpa [k] using h.one.1

end IsSig
end MumfordTateTateForms.LG

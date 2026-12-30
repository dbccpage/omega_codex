import Gln.GaussianModel.Foundations.Zeros.Binomial.Combs

noncomputable section
namespace FiniteCoverTheory.Cost.Slopes
open GaussianFoundations GaussianFoundations.Zeros GaussianFoundations.Zeros.Binom MeasureTheory Filter Topology Set Real
open scoped ContDiff

variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {A Φ : ℝ → ℝ}

structure Silent (Φ : ℝ → ℝ) : Prop where
  left : Left Φ
  lip : Lip Φ
  nonneg : 0 ≤ Φ
  integrable : Integrable Φ
  tilde (t) : zetaOrder t ≠ 0 → tilde Φ t = 0

theorem exists_silent (s : ContDiff ℝ ∞ A) (n : 0 ≤ A) (z : Function.support A = Ioo (-1 / 20) (11 / 20)) :
    ∃ Φ, Silent Φ ∧ ∀ ξ ≥ -1 / 10, Φ ξ = A ξ := by
  have cA := s.continuous
  have z₁ {v} (h : 11 / 20 ≤ v) : A v = 0 := Function.notMem_support.1 (z ▸ fun m => m.2.not_ge h)
  have z₂ (v) (h : 1 ≤ |v|) : A v = 0 := Function.notMem_support.1 (z ▸ fun m => (abs_lt.2 ⟨by linarith [m.1], by linarith [m.2]⟩).not_ge h)
  let g (v) := exp (-v) * deriv A v
  have sg : ContDiff ℝ ∞ g := contDiff_neg.exp.mul s.deriv'
  have d (v) : HasDerivAt A (exp v * g v) v := by
    simpa [g, ← mul_assoc, ← exp_add] using (s.differentiable (by simp) v)
  have ν : 0 < ∫ v in -1..1, exp v * A v := intervalIntegral.integral_pos (by norm_num) (by fun_prop) (fun v _ => mul_nonneg (exp_pos v).le (n v))
    ⟨0, by simp, by simpa using (n 0).lt_of_ne' (z.ge (by norm_num))⟩
  obtain ⟨δ, V, p, l, hV, hν⟩ : ∃ δ V : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∫ v in -1..1, |deriv g v| ≤ V ∧ ∫ v in -1..1, exp v * A v = 8 * V * δ ^ 2 := by
    have : ∀ᶠ δ : ℝ in 𝓝 0, (∫ v in -1..1, |deriv g v|) * (8 * δ ^ 2) < ∫ v in -1..1, exp v * A v :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using ν)
    obtain ⟨δ, p, a, b⟩ := (this.and (eventually_le_nhds one_half_pos)).exists_gt
    exact ⟨δ, _, p, b, (le_div_iff₀ (by positivity)).2 a.le, by field_simp⟩
  have V₀ : 0 ≤ V := (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _).trans hV
  obtain ⟨R, lR, hR⟩ := hasLogShiftSum_smooth d (fun v => (sg.differentiable (by simp) v).hasDerivAt) (sg.continuous_deriv (by simp)) n zero_le_one z₂
  obtain ⟨P, lP, hP⟩ := hasLogShiftSum_parabola p
  let φ (ξ : ℝ) := exp ξ * max (δ - exp ξ) 0
  let Φ (ξ : ℝ) := R ξ + 48 * V / δ * P ξ
  have lip : Lip Φ := lR.add (lP.mul _)
  have teeth (ξ) : HasLogShiftSum (fun ξ => A ξ - 48 * V / δ * φ ξ) ξ (Φ ξ) := by
    convert (hR ξ).2.sub ((hP ξ).1.mul_left (48 * V / δ)) using 1
    simp only [Φ, hν]; field_simp; ring
  have far {ξ} (h : δ ≤ exp ξ) : HasLogShiftSum A ξ (Φ ξ) := (teeth ξ).congr_fun fun n => by
    simp [φ, h.trans (exp_le_exp.2 (le_add_of_nonneg_right (log_nonneg (x := n + 1) (by simp))))]
  have near (ξ) (h : ξ ≥ -1 / 10) : Φ ξ = A ξ := by
    refine ((far (by linarith [add_one_le_exp ξ])).unique (hasSum_single 0 fun n h => z₁ ?_)).trans (by simp)
    linarith [log_two_gt_d9, log_le_log two_pos (show (2 : ℝ) ≤ n + 1 by norm_cast; omega)]
  have pos (ξ) : 0 ≤ Φ ξ := by
    rcases le_total δ (exp ξ) with h | h
    · exact (far h).nonneg fun _ => n _
    · simp only [Φ]; grw [← neg_le_of_abs_le (hR ξ).1, hV, ← (hP ξ).2.2 h]; field_simp; simp
  have zero (ξ) (h : ξ ≥ 1) : Φ ξ = 0 := by rw [near ξ (by linarith), z₁ (by linarith)]
  have upper (ξ) : |Φ ξ| ≤ 9 * V * (Iic 1).indicator (fun ξ => exp (1 * ξ)) ξ := by
    rcases le_or_gt ξ 1 with h | h
    · rw [abs_of_nonneg (pos ξ), indicator_of_mem (mem_Iic.2 h), one_mul]
      simp only [Φ]; grw [le_of_abs_le (hR ξ).1, hV, (hP ξ).2.1]; field_simp; linarith
    · simp [zero ξ h.le, h]
  have left : Left Φ := ⟨lip.continuous, ⟨9 * V * exp 1, fun ξ => (upper ξ).trans (by
    gcongr; exact indicator_apply_le' (by simp) fun _ => (exp_pos 1).le)⟩, zero⟩
  have left' : Left fun ξ => A ξ - 48 * V / δ * φ ξ := by
    obtain ⟨a, b⟩ := (compact_window z₂).exists_bound_of_continuous cA
    refine ⟨by fun_prop, ⟨a + 48 * V / δ * δ ^ 2, fun ξ => norm_sub_le_of_le (b ξ) ?_⟩, fun ξ h => ?_⟩
    · rw [norm_of_nonneg (by positivity)]; gcongr
      simp only [φ, mul_max_of_nonneg _ _ (exp_pos ξ).le]
      exact max_le (by nlinarith [sq_nonneg (δ - exp ξ), exp_pos ξ]) (by rw [mul_zero]; positivity)
    · simp [φ, z₁ (show 11 / 20 ≤ ξ by linarith), show δ ≤ exp ξ by linarith [add_one_le_exp ξ]]
  exact ⟨Φ, ⟨left, lip, pos, (integrable_left one_pos _).mono' lip.continuous.aestronglyMeasurable (.of_forall upper),
    fun _ => left'.tilde_hasLogShiftSum left teeth⟩, near⟩

variable [Riemann] (g : S.Gives 𝓔)
include g

theorem Silent.truncate (h : Silent Φ) : ∃ c ≥ 0, ∃ C ≥ 0, ∀ m ≥ 0, ∃ Ψ, 𝓔.Tame (plain Z Ψ) ∧ 𝓔.E (plain Z Ψ) ≤ C * exp (-m) ∧ 0 ≤ Ψ ∧ Ψ ≤ Φ ∧
    (∀ ξ ≥ -1, Ψ ξ = Φ ξ) ∧ ∀ ξ ≤ -m - c, Ψ ξ = 0 := by
  obtain ⟨l, ⟨K, k⟩, n, -, z⟩ := h
  obtain ⟨c, b⟩ := l.bdd
  obtain ⟨C, d⟩ := Left.decay ((K + max K 1) * 1)
  refine ⟨c + 1, by linarith [(abs_nonneg _).trans (b 0)], |(∑' t : ℝ, zetaOrder t / (1 + t ^ 2)) * C|, abs_nonneg _, fun m m₀ => ?_⟩
  let Ψ (ξ : ℝ) := min (Φ ξ) (max (ξ + (m + c + 1)) 0)
  have lip : LipschitzWith (max K 1) Ψ := k.min ((isometry_add_right _).lipschitzWith.max_const 0)
  have pos (ξ) : 0 ≤ Ψ ξ := le_min (n ξ) (le_max_right ..)
  have le (ξ) : |Ψ ξ| ≤ c := by rw [abs_of_nonneg (pos ξ)]; exact min_le_of_left_le (le_of_abs_le (b ξ))
  have left : Left Ψ := ⟨lip.continuous, ⟨c, le⟩, fun ξ h => by simp [Ψ, l.zero ξ h]⟩
  have eq {ξ} (h : -m - 1 ≤ ξ) : Ψ ξ = Φ ξ := min_eq_left (le_max_of_le_left (by linarith [le_of_abs_le (b ξ)]))
  have zero (ξ) (h : ξ ≤ -m - (c + 1)) : Ψ ξ = 0 := (min_le_of_right_le (max_le (by linarith) le_rfl)).antisymm (pos ξ)
  obtain ⟨tame, e⟩ := tame_plain g ⟨_, lip⟩ pos (.intro (isCompact_Icc (a := -m - (c + 1)) (b := 1)) fun ξ h => by
    rcases not_and_or.1 h with h | h
    exacts [zero ξ (by linarith), left.zero ξ (by linarith)]) left.zero
  refine ⟨Ψ, tame, ?_, pos, fun _ => min_le_left .., fun ξ h => eq (by linarith), zero⟩
  have lf := (k.sub lip).comp (isometry_add_right (-m)).lipschitzWith
  have key (t : ℝ) : zetaOrder t * ‖Zeros.tilde Ψ t‖ ^ 2 ≤ zetaOrder t / (1 + t ^ 2) * C * exp (-m) := by
    by_cases o : zetaOrder t = 0
    · simp [o]
    have a := d _ ⟨lf.continuous, ⟨c + c, fun ξ => (abs_sub ..).trans (add_le_add (b _) (le _))⟩,
      fun ξ h => sub_eq_zero.2 (eq (by linarith)).symm⟩ lf t
    have s : lap (fun ξ => Φ ξ - Ψ ξ) (1 / 2 + t * Complex.I) = Zeros.tilde Φ t - Zeros.tilde Ψ t := by
      simp only [lap, Complex.ofReal_sub, sub_mul]; exact integral_sub (l.integrable (by simp)) (left.integrable (by simp))
    rw [Function.comp_def, show Zeros.tilde _ t = _ from lap_add_right (fun ξ => Φ ξ - Ψ ξ) (1 / 2 + t * Complex.I) (-m), s, z t o, norm_mul, mul_pow,
      Complex.norm_exp, ← exp_nat_mul] at a
    replace a : exp m * ‖Zeros.tilde Ψ t‖ ^ 2 ≤ C / (1 + t ^ 2) := by simpa using a
    grw [(le_div_iff₀' (exp_pos m)).2 a, exp_neg]; exact le_of_eq (by ring)
  have s := (Riemann.summable.mul_right C).mul_right (exp (-m))
  have := (s.of_nonneg_of_le (fun _ => by positivity) key).tsum_le_tsum key s
  rw [← e, tsum_mul_right, tsum_mul_right] at this
  grw [← le_abs_self, ← this]; linarith [𝓔.nonneg tame.1]

structure Fills (𝓔 : Energy Z) (A : ℝ → ℝ) (w C m : ℝ) (Ψ : Z → ℝ) : Prop where
  fin : 𝓔.Fin Ψ
  energy : 𝓔.E Ψ ≤ C * exp (-m)
  mass : mass Ψ = w - exp (-m)
  le (z) : Ψ z ≤ C
  near {z} : -1 / 10 ≤ Z.pos z → Ψ z = A (Z.pos z)
  far {z} : Z.pos z ≤ -m - C → Ψ z = 0

theorem exists_fills (s : ContDiff ℝ ∞ A) (n : 0 ≤ A) (z : Function.support A = Ioo (-1 / 20) (11 / 20)) :
    ∀ᶠ w in atTop, ∃ C ≥ 1, ∀ m ≥ 0, ∃ Ψ, Fills 𝓔 A w C m Ψ := by
  obtain ⟨Φ, h, near⟩ := exists_silent s n z
  obtain ⟨c, c₀, C, C₀, H⟩ := h.truncate g
  obtain ⟨b, hb⟩ := h.left.bdd
  have b₀ := (abs_nonneg _).trans (hb 0)
  have μ : 0 < ∫ ξ, A ξ := s.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := 0)
    (.of_support_subset_isCompact isCompact_Icc (z.le.trans Ioo_subset_Icc_self)) n (z.ge (by norm_num))
  filter_upwards [eventually_ge_atTop ((∫ ξ, Φ ξ) + 1), eventually_ge_atTop 0] with w l w₀
  have r₀ := div_nonneg w₀ μ.le
  obtain ⟨D, d₁, d₂, d₃⟩ := ((eventually_ge_atTop (c + 1)).and ((eventually_ge_atTop ((w / ∫ ξ, A ξ) ^ 2 * C)).and
    (eventually_ge_atTop ((w / ∫ ξ, A ξ) * b)))).exists
  refine ⟨D, by linarith, fun m m₀ => ?_⟩
  obtain ⟨Ψ, tame, e, pos, le, eq, zero⟩ := H m m₀
  have i : Integrable (plain Z Ψ) := (𝓔.profile tame.1).isBdd.integrable
  have lo : ∫ ξ, A ξ ≤ mass (plain Z Ψ) := (mass_plain (Z := Z) A).ge.trans <| integral_mono_of_nonneg (.of_forall fun _ => n _) i (.of_forall fun σ => by
    by_cases a : A (Z.pos σ) = 0
    · exact a.trans_le (pos _)
    · have := (z.le a).1; simp only [plain]; rw [eq _ (by linarith), near _ (by linarith)])
  have hi : mass (plain Z Ψ) ≤ ∫ ξ, Φ ξ := (mass_plain Ψ).trans_le (integral_mono_of_nonneg (.of_forall pos) h.integrable (.of_forall le))
  have p := μ.trans_le lo
  obtain ⟨t, t₀, t₁, t₂⟩ : ∃ t ≥ 0, 1 + t ≤ w / ∫ ξ, A ξ ∧ (1 + t) * mass (plain Z Ψ) = w - exp (-m) := by
    refine ⟨(w - exp (-m)) / mass (plain Z Ψ) - 1, sub_nonneg.2 ((one_le_div p).2 ?_), ?_, by field_simp; ring⟩
    · linarith [exp_le_one_iff.2 (neg_nonpos.2 m₀)]
    · rw [add_sub_cancel]; gcongr; linarith [exp_pos (-m)]
  obtain ⟨f₁, e₁⟩ := 𝓔.shift (Z.real (-1)) tame.1
  obtain ⟨f₂, e₂⟩ := 𝓔.smul f₁ t₀
  obtain ⟨f₃, e₃⟩ := 𝓔.add tame.1 f₂
  have val (σ) : (plain Z Ψ + t • Zeros.shift (Z.real (-1)) (plain Z Ψ)) σ = Ψ (Z.pos σ) + t * Ψ (Z.pos σ + 1) := by
    simp [plain, Zeros.shift, Z.pos_mul]
  have up (ξ) : Ψ ξ ≤ b := (le ξ).trans (le_of_abs_le (hb ξ))
  refine ⟨_, f₃, ?_, ?_, fun σ => ?_, fun {σ} k => ?_, fun {σ} k => ?_⟩
  · have E₀ := 𝓔.nonneg tame.1
    grw [e₂, e₁, show Z.exp (Z.real (-1)) ≤ 1 by simp [Flow.exp]] at e₃
    rw [one_mul, sqrt_mul' _ E₀, sqrt_sq t₀, ← one_add_mul, sqrt_le_iff, mul_pow, sq_sqrt E₀] at e₃
    grw [e₃.2, t₁, e, ← d₂, mul_assoc]
  · rw [← t₂, mass, integral_add' i (𝓔.profile f₂).isBdd.integrable]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, Zeros.shift, integral_mul_right_eq_self, mass, one_add_mul]
  · grw [val, up, up, ← d₃, ← t₁, one_add_mul]
  · rw [val, eq _ (by linarith), eq _ (by linarith), near _ k, near _ (by linarith),
      Function.notMem_support.1 (show Z.pos σ + 1 ∉ Function.support A from z ▸ fun m => by linarith [m.2])]; simp
  · rw [val, zero _ (by linarith), zero _ (by linarith)]; simp

end FiniteCoverTheory.Cost.Slopes

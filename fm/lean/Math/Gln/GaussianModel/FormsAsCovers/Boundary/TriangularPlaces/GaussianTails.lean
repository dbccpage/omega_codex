import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.MassComparison

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology Real
open scoped ENNReal
variable {n : ℕ} {c : Chain n} (g : Gap c.fwd.1) {O K U : Set (Fin n → 𝔸)} {φ : Test (Fin n) ℝ} {s t t' X : ℝ}

def lifted (t : ℝ) : Measure (Fin g.ℓ ⊕ Fin n → 𝔸) := g.μ.withDensity fun z => .ofReal (weight g.m t (arg z))

theorem ball_eq (m : MeasurableSet O) (t) : g.ball t O = lifted g t (pt ⁻¹' O) := Measure.map_apply continuous_pt.measurable m

theorem scale_two (t) : c.fwd.scale 2 (g.ρ t) = g.ρ (t + log 2) := by simpa using g.scale_eq two_ne_zero t

theorem le_next (t) : g.ρ t ≤ g.ρ (t + log 2) := g.mono.monotone (by linarith [log_pos one_lt_two])

theorem period_gap (t) : period c 2 (g.ρ t) = bumpMass c (g.ρ (t + log 2)) - bumpMass c (g.ρ t) := by
  rw [period, scale_two, abs_of_nonneg (sub_nonneg.2 (bumpMass_mono c (le_next g t)))]

theorem period_gap_pos (t) : 0 < period c 2 (g.ρ t) := by
  rw [period_gap, sub_pos]; exact strictMono_reparam c (g.mono (by linarith [log_pos one_lt_two]))

theorem not_ball (t) : ¬IsBall c.fwd.1 (g.ρ t) := fun ⟨_, p, pp, _, h⟩ => by
  have e := h (p + 1) (by simp [pp.ne_one])
  rw [g.scale_eq (by positivity), g.mono.injective.eq_iff, add_eq_left] at e
  exact (log_pos (by simpa using pp.pos)).ne' e

theorem exists_top (m : s ∉ range g.ρ) (l : g.ρ t ≤ s) : ∃ b ≤ s, IsBall c.fwd.1 b ∧ Tendsto g.ρ atTop (𝓝 b) ∧ ∀ t, g.ρ t < b := by
  obtain ⟨b, -, bs, up⟩ := g.above m l
  have B : BddAbove (range g.ρ) := ⟨b, forall_mem_range.2 up⟩
  have lt (t) : g.ρ t < ⨆ t, g.ρ t := (g.mono (lt_add_one t)).trans_le (le_ciSup B _)
  obtain ⟨b', h, l, k⟩ := g.above (fun ⟨t, e⟩ => (lt t).ne e) (lt 0).le
  exact ⟨_, (ciSup_le up).trans bs, l.antisymm (ciSup_le k) ▸ h, tendsto_atTop_ciSup g.mono.monotone B, lt⟩

theorem exists_bot (m : s ∉ range g.ρ) (l : s ≤ g.ρ t) : ∃ b ≥ s, IsBall c.fwd.1 b ∧ Tendsto g.ρ atBot (𝓝 b) ∧ ∀ t, b < g.ρ t := by
  have below {s} (m : s ∉ range g.ρ) (l : s ≤ g.ρ t) : ∃ b, IsBall c.fwd.1 b ∧ s ≤ b ∧ ∀ t, b ≤ g.ρ t :=
    (g.ends m).imp fun _ h => ⟨h.1, h.2.resolve_left fun k => m ⟨t, ((k.2 t).trans k.1).antisymm l⟩⟩
  obtain ⟨b, -, bs, up⟩ := below m l
  have B : BddBelow (range g.ρ) := ⟨b, forall_mem_range.2 up⟩
  have lt (t) : ⨅ t, g.ρ t < g.ρ t := (ciInf_le B _).trans_lt (g.mono (sub_one_lt t))
  obtain ⟨b', h, l, k⟩ := below (fun ⟨t, e⟩ => (lt t).ne' e) (lt t).le
  exact ⟨_, bs.trans (le_ciInf up), l.antisymm (le_ciInf k) ▸ h, tendsto_atBot_ciInf g.mono.monotone B, lt⟩

theorem shift_le {z} (m : z ∈ g.H) (l : t ≤ t') (p : ∀ x, 0 ≤ φ x) (e : ∀ x, φ (-x) = φ x) :
    exp (-(π * exp (-2 * t)) * ‖arg z‖ ^ 2) * ∫ x, φ x ∂c.fwd.green (g.ρ t) (g.ρ t') ≤ ∫ x, Test.translate (pt z) φ x ∂c.fwd.green (g.ρ t) (g.ρ t') := by
  have key {r} (l : t ≤ r) : exp (-(π * exp (-2 * t)) * ‖arg z‖ ^ 2) * ∫ x, weight g.m r (arg x) * φ (pt x) ∂g.μ ≤
      ∫ x, weight g.m r (arg x) * Test.translate (pt z) φ (pt x) ∂g.μ := by
    have := g.haar.isNegInvariant
    have i := (MeasurePreserving.mk (measurable_const_add z) (g.haar.map_add z m)).integrable_comp_of_integrable
      (g.integrable_weight g.m r (Test.translate (pt z) φ))
    rw [← g.haar.integral_add m fun x => weight g.m r (arg x) * Test.translate (pt z) φ (pt x)]
    simp only [Function.comp_def, map_add, Test.translate_apply, add_sub_cancel_left] at i ⊢
    refine le_of_mul_le_mul_left ?_ two_pos
    conv_rhs => rw [two_mul]; arg 1; rw [← integral_neg_eq_self]
    rw [← integral_add i.comp_neg i, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono (((g.integrable_weight g.m r φ).const_mul _).const_mul _) (i.comp_neg.add i) fun x => ?_
    simp only [map_neg, e, ← add_mul, ← mul_assoc, ← sub_eq_add_neg]
    refine mul_le_mul_of_nonneg_right ?_ (p _)
    have mean (x y : ℝ) : 2 * exp (2⁻¹ * x + 2⁻¹ * y) ≤ exp x + exp y := by
      have := convexOn_exp.2 (mem_univ x) (mem_univ y) (inv_nonneg.2 two_pos.le) (inv_nonneg.2 two_pos.le) (by norm_num)
      simp only [smul_eq_mul] at this; linarith
    rw [mul_assoc 2]
    simp only [weight, ← exp_add]
    refine le_trans ?_ (mean _ _)
    gcongr 2 * exp ?_
    have : π * exp (-2 * r) * ‖arg z‖ ^ 2 ≤ π * exp (-2 * t) * ‖arg z‖ ^ 2 := by gcongr π * exp ?_ * _; linarith
    rw [norm_sub_sq_real, norm_add_sq_real]; linarith
  have form {ψ : Test (Fin n) ℝ} (p : ∀ x, 0 ≤ ψ x) :
      .ofReal (∫ x, ψ x ∂g.shell t t') = ∫⁻ r in Ioc t t', .ofReal (∫ x, weight g.m r (arg x) * ψ (pt x) ∂g.μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (g.integrates_shell t t' ψ) (.of_forall p), g.lintegral_shell ψ.continuous.measurable.ennreal_ofReal]
    refine lintegral_congr fun r => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (g.integrable_weight g.m r ψ) (.of_forall fun _ => mul_nonneg (weight_pos ..).le (p _))]
    simp only [ENNReal.ofReal_mul' (p _)]
  have q (x) : 0 ≤ Test.translate (pt z) φ x := p _
  rw [g.green_eq l, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg q), ENNReal.ofReal_mul (exp_pos _).le, form p, form q,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' measurableSet_Ioc fun r h => ENNReal.ofReal_mul (exp_pos _).le ▸ ENNReal.ofReal_le_ofReal (key h.1.le)

variable {g} (hm : g.m ≤ n + 2)
include hm

theorem lifted_le {E} (m : MeasurableSet E) (l : t ≤ t') (p : 0 ≤ X) (h : ∀ z ∈ g.H, z ∈ E → X ≤ ‖arg z‖) :
    lifted g t E ≤ .ofReal (exp ((n + 2) * (t' - t) - π * (exp (-2 * t) - exp (-2 * t')) * X ^ 2)) * lifted g t' E := by
  rw [lifted, lifted, withDensity_apply _ m, withDensity_apply _ m, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' m (g.haar.ae_mem.mono fun z a b => ?_)
  simp only [← ENNReal.ofReal_mul (exp_pos _).le, weight, ← exp_add]
  gcongr ENNReal.ofReal (exp ?_)
  have : 0 ≤ exp (-2 * t) - exp (-2 * t') := sub_nonneg.2 (exp_le_exp.2 (by linarith))
  have : π * (exp (-2 * t) - exp (-2 * t')) * X ^ 2 ≤ π * (exp (-2 * t) - exp (-2 * t')) * ‖arg z‖ ^ 2 := by gcongr; exact h z a b
  linarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.2 l)]

theorem ball_le_ball (m : MeasurableSet O) (l : t ≤ t') (k : t' ≤ t + log 2) : g.ball t O ≤ .ofReal (exp ((n + 2) * log 2)) * g.ball t' O := by
  rw [ball_eq g m, ball_eq g m]
  refine (lifted_le hm (continuous_pt.measurable m) l le_rfl fun _ _ _ => norm_nonneg _).trans ?_
  rw [zero_pow two_ne_zero, mul_zero, sub_zero]; gcongr; linarith

theorem ball_le_green (m : MeasurableSet O) (t) :
    g.ball t O ≤ .ofReal (exp ((n + 2) * log 2) / log 2) * c.fwd.green (g.ρ t) (g.ρ (t + log 2)) O := by
  have p := log_pos one_lt_two
  rw [g.green_eq (by linarith), g.shell_apply m, ENNReal.ofReal_div_of_pos p, ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl ENNReal.ofReal_ne_top), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact le_trans (by simp) (setLIntegral_mono' measurableSet_Ioc fun r h => ball_le_ball hm m h.1.le h.2)

theorem green_le_ball (m : MeasurableSet O) (t) :
    c.fwd.green (g.ρ t) (g.ρ (t + log 2)) O ≤ .ofReal (exp ((n + 2) * log 2) * log 2) * g.ball (t + log 2) O := by
  have p := log_pos one_lt_two
  rw [g.green_eq (by linarith), g.shell_apply m, ENNReal.ofReal_mul' p.le, mul_right_comm]
  exact (setLIntegral_mono' measurableSet_Ioc fun r h => ball_le_ball hm m h.2 (by linarith [h.1])).trans (by simp)

theorem shell_le (m : MeasurableSet O) (h : ∀ z ∈ g.H, pt z ∈ O → exp t ≤ ‖arg z‖) (t₀) :
    g.shell t₀ t O ≤ .ofReal (exp ((n + 3) ^ 2)) * g.ball t O := by
  have key : ∀ r ∈ Iic t, g.ball r O ≤ .ofReal (exp r) * (.ofReal (exp ((n + 3) ^ 2 - t)) * g.ball t O) := fun r l => by
    rw [ball_eq g m, ball_eq g m, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    refine (lifted_le hm (continuous_pt.measurable m) l (exp_pos t).le h).trans ?_
    gcongr ENNReal.ofReal (exp ?_) * _
    have q := quadratic_le_exp_of_nonneg (x := 2 * (t - r)) (by linarith [l.out])
    have e : (exp (-2 * r) - exp (-2 * t)) * exp t ^ 2 = exp (2 * (t - r)) - 1 := by
      rw [← exp_nat_mul, sub_mul, ← exp_add, ← exp_add, ← exp_zero]; congr 2 <;> push_cast <;> ring
    rw [mul_assoc π, e]
    have : 0 ≤ exp (2 * (t - r)) - 1 := by nlinarith [l.out]
    nlinarith [pi_gt_three, sq_nonneg (t - r - (n + 3)), l.out, sq_nonneg (t - r), sq_nonneg ((n : ℝ) + 3)]
  rw [g.shell_apply m]
  refine ((lintegral_mono_set Ioc_subset_Iic_self).trans (setLIntegral_mono' measurableSet_Iic key)).trans_eq ?_
  rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Iic t) (.of_forall exp_nonneg), integral_exp_Iic,
    ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_sub_cancel]

omit hm

theorem exists_ball_le (k : IsCompact K) : ∃ C > 0, ∀ {c : Chain n} {g : Gap c.fwd.1}, g.m ≤ n + 2 → ∀ t u,
    g.ball t ((u + ·) ⁻¹' K) ≤ .ofReal (C * period c 2 (g.ρ t)) := by
  obtain ⟨C, p, h⟩ := exists_measure_le k
  refine ⟨exp ((n + 2) * log 2) / log 2 * C, by positivity, fun {c g} hm t u => ?_⟩
  grw [ball_le_green hm (measurable_const_add u k.measurableSet), h c u (le_next g t), ← ENNReal.ofReal_mul (by positivity), period_gap, mul_assoc]

theorem exists_tail_le (k : IsCompact K) {ε : ℝ} (p : 0 < ε) : ∃ L > 0, ∀ {c : Chain n} {g : Gap c.fwd.1}, g.m ≤ n + 2 → ∀ t u,
    lifted g (t + log 2) ({z | L * exp t ≤ ‖arg z‖} ∩ pt ⁻¹' ((u + ·) ⁻¹' K)) ≤ .ofReal (ε * period c 2 (g.ρ t)) := by
  obtain ⟨C, C0, h⟩ := exists_ball_le k
  obtain ⟨D, D0, d⟩ := exists_period_scale n two_ne_zero
  have T : Tendsto (fun L : ℝ => exp ((n + 2) * log 2 - π * (3 / 16) * L ^ 2)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity))))
  obtain ⟨L, L0, l⟩ := ((eventually_gt_atTop 0).and (T.eventually (ge_mem_nhds (show 0 < ε / (C * (D * D)) by positivity)))).exists
  refine ⟨L, L0, fun {c g} hm t u => ?_⟩
  have m := measurable_const_add u k.measurableSet
  have d (t) := scale_two g t ▸ d c (g.ρ t) two_ne_zero
  have e (t) : exp (-2 * (t + log 2)) = exp (-2 * t) / 4 := by
    rw [show -2 * (t + log 2) = -2 * t - log 2 - log 2 by ring, exp_sub, exp_sub, exp_log two_pos]; ring
  have e' : exp (-2 * t) * exp t ^ 2 = 1 := by simp [← exp_nat_mul, ← exp_add]
  refine (lifted_le (t' := t + log 2 + log 2) hm ((isClosed_le continuous_const continuous_arg.norm).measurableSet.inter (continuous_pt.measurable m))
    (by linarith [log_pos one_lt_two]) (by positivity) fun _ _ h => h.1).trans ?_
  rw [show π * (exp (-2 * (t + log 2)) - exp (-2 * (t + log 2 + log 2))) * (L * exp t) ^ 2 = π * (3 / 16) * L ^ 2 by
    simp only [e]; linear_combination π * (3 / 16) * L ^ 2 * e', add_sub_cancel_left]
  grw [l, measure_mono inter_subset_right, ← ball_eq g m, h hm, d, d, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))

theorem exists_core (k : IsCompact K) {ε : ℝ} (p : 0 < ε) : ∃ L > 0, ∃ δ > 0, ∀ {c : Chain n} {g : Gap c.fwd.1}, g.m ≤ n + 2 → ∀ {t u O},
    MeasurableSet O → O ⊆ (u + ·) ⁻¹' K → .ofReal (ε * period c 2 (g.ρ t)) ≤ c.fwd.green (g.ρ t) (g.ρ (t + log 2)) O →
    .ofReal (δ * period c 2 (g.ρ t)) ≤ lifted g (t + log 2) ({z | ‖arg z‖ ≤ L * exp t} ∩ pt ⁻¹' O) := by
  obtain ⟨A, e⟩ : ∃ A, exp ((n + 2) * log 2) * log 2 = A := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [← e]; positivity
  obtain ⟨L, L0, h⟩ := exists_tail_le k (ε := ε / A / 2) (by positivity)
  refine ⟨L, L0, ε / A / 2, by positivity, fun {c g} hm t u O m s l => ?_⟩
  have := period_gap_pos g t
  have a : g.ball (t + log 2) O ≤ lifted g (t + log 2) ({z | ‖arg z‖ ≤ L * exp t} ∩ pt ⁻¹' O) + .ofReal (ε / A / 2 * period c 2 (g.ρ t)) := by
    grw [← h hm t u, ← measure_union_le, ball_eq g m]
    exact measure_mono fun z m => (le_total ‖arg z‖ (L * exp t)).imp (⟨·, m⟩) (⟨·, s m⟩)
  refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (le_trans ?_ a)
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 A0).ne' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul A0.le]
  exact le_trans (ENNReal.ofReal_le_ofReal (le_of_eq (by field))) (l.trans (e ▸ green_le_ball hm m t))

end FormsAsCovers.Boundary.Bars

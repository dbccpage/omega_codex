import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.NewtonPotential
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.StripCover

noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open Grand NumberField Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch FormsAsCovers.Infinity.Pole Set Real
open FormsAsCovers.Graph (IsGauss base)
open FormsAsCovers.Tube (view)

def slant (q : ℂ × ℝ) : ℂ := ((‖q.1‖ ^ 2 + q.2 ^ 2) ^ 5)⁻¹ • q.1 ^ 4

abbrev height (x : Point 1) : ℝ := ‖x.2.1 0 * x.2.2 0‖

theorem Near.mono {c r s x} (h : Near c r x) (l : r ≤ s) : Near c s x := ⟨h.1.trans l, h.2.imp fun _ => .imp_right (·.trans l)⟩

theorem unit_pow {u : GaussianInt} (e : ‖(u : ℂ)‖ = 1) : (u : ℂ) ^ 4 = 1 := by
  rw [Complex.norm_def, sqrt_eq_one, ← GaussianInt.intCast_real_norm, Int.cast_eq_one, Zsqrtd.norm_def] at e
  obtain ⟨a, b⟩ := u
  obtain ⟨_, _, _, _⟩ : -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 := by dsimp at e; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  rw [← map_pow, ← map_one GaussianInt.toComplex]; congr 1
  revert e; interval_cases a <;> interval_cases b <;> decide

variable {ψ : ℝ → ℝ}

def HalfBallBeyondDepth (ψ : ℝ → ℝ) (L : ℝ) (c : ℂ) (s : ℝ) : Prop := 0 < s ∧ s ≤ ‖c‖ ∧ L ≤ log (‖c‖ / s) * ψ (-log (‖c‖ ^ 2))

section
variable (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (one : ψ ≤ 1)
include near one

theorem HalfBallBeyondDepth.le {L c s} (h : HalfBallBeyondDepth ψ L c s) (p : 0 < L) : ‖c‖ ∈ Icc (89 / 100) (28 / 25) ∧ s ≤ 2 * exp (-L) ∧ log (‖c‖ / s) * s ≤ 2 := by
  obtain ⟨s0, le, deep⟩ := h
  have c0 := s0.trans_le le
  have small := abs_le.1 (near _ (right_ne_zero_of_mul (p.trans_le deep).ne'))
  have up : ‖c‖ ^ 2 ≤ (4 / 5)⁻¹ := le_inv_of_le_inv₀ (by simp) (by linarith [one_sub_inv_le_log_of_pos (pow_pos c0 2)])
  have two : ‖c‖ ≤ 28 / 25 := by nlinarith
  refine ⟨⟨by nlinarith [log_le_sub_one_of_pos (pow_pos c0 2)], two⟩, ?_, ?_⟩
  · grw [deep.trans (mul_le_of_le_one_right (log_nonneg ((one_le_div s0).2 le)) (one _)), Real.exp_neg, exp_log (by positivity), inv_div, two]; linarith
  grw [log_le_self (by positivity), div_mul_cancel₀ _ s0.ne']; linarith

theorem eventually_halfBallBeyondDepth (smooth : ContDiff ℝ 1 ψ) {Λ : ℝ} (Λ1 : 1 ≤ Λ) : ∀ᶠ C : ℝ in atTop, ∀ ⦃L c s⦄, HalfBallBeyondDepth ψ L c s → C ≤ L → Λ * s ≤ 1 / 200 ∧ ∀ ⦃r x⦄, Near c r x → r ≤ Λ * s →
    ‖slant (x.1 0 0, height x) - slant (c, 0)‖ ≤ C * r ∧ ‖x.1 0 0‖ ∈ Icc (22 / 25) (9 / 8) ∧ (0 < height x → HalfBallBeyondDepth ψ (L - C) (x.1 0 0) (height x)) := by
  obtain ⟨K, lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := fun q : ℂ × ℝ => (slant q, ψ (-log (‖q.1‖ ^ 2))))
    (((isCompact_closedBall 0 2).diff (Metric.isOpen_ball (x := 0) (ε := 1 / 2))).prod (isCompact_Icc (a := 0) (b := 1))) fun q m => by
      have : 0 < ‖q.1‖ := one_half_pos.trans_le (by simpa using m.1.2)
      have sq : ContDiffAt ℝ 1 (fun q : ℂ × ℝ => ‖q.1‖ ^ 2) q := contDiffAt_fst.norm_sq ℝ
      exact (ContDiffAt.exists_lipschitzOnWith (𝕂 := ℝ) (((((sq.add (contDiffAt_snd.pow 2)).pow 5).inv (by positivity)).smul (contDiffAt_fst.pow 4)).prodMk
        (smooth.contDiffAt.comp q (sq.log (by positivity)).neg))).imp fun _ => .imp fun _ => .imp_left mem_nhdsWithin_of_mem_nhds
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (K : ℝ), eventually_ge_atTop (2 * (K * Λ) + log (2 * Λ)),
    ((tendsto_exp_neg_atTop_nhds_zero.const_mul 2).const_mul Λ).eventually_le_const (u := 1 / 200) (by simp)] with C C0 l₁ l₂ l₃ L c s h le
  obtain ⟨⟨lo, hi⟩, tiny, area⟩ := h.le near one (C0.trans_le le)
  obtain ⟨s0, low, deep⟩ := h
  have small : Λ * s ≤ 1 / 200 := by grw [tiny, ← le, l₃]
  refine ⟨small, fun r x ⟨(t : height x ≤ r), u, e, close⟩ wide => ?_⟩
  have len : ‖x.1 0 0 * u 0‖ = ‖x.1 0 0‖ := by rw [norm_mul, e, mul_one]
  obtain ⟨lo', hi'⟩ := abs_le.1 (len ▸ (abs_norm_sub_norm_le ..).trans close)
  have t0 : 0 ≤ height x := norm_nonneg _
  replace lip := (lip.dist_le_mul (x.1 0 0 * u 0, height x) ⟨⟨by rw [mem_closedBall_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith⟩, t0, by linarith⟩ (c, 0)
    ⟨⟨by rw [mem_closedBall_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith⟩, by simp⟩).trans
      (mul_le_mul_of_nonneg_left (max_le ((dist_eq_norm ..).trans_le close) ((dist_zero_right _).trans_le ((norm_norm _).trans_le t))) K.2)
  replace lip := max_le_iff.1 lip
  refine ⟨?_, ⟨by linarith, by linarith⟩, fun t0 => ⟨t0, by linarith, ?_⟩⟩
  · refine le_trans ?_ (lip.1.trans (mul_le_mul_of_nonneg_right l₁ (t0.trans t)))
    simp only [dist_eq_norm, slant, len, mul_pow _ (u 0 : ℂ), unit_pow e, mul_one, le_rfl]
  have E0 := log_nonneg ((one_le_div s0).2 low); have κ0 := log_nonneg (show 1 ≤ 2 * Λ by linarith)
  have first : L - 2 * (K * Λ) ≤ log (‖c‖ / s) * ψ (-log (‖x.1 0 0‖ ^ 2)) := by
    have := (abs_le.1 (lip.2.trans (mul_le_mul_of_nonneg_left wide K.2))).1
    dsimp only at this; rw [len] at this
    linarith [mul_le_mul_of_nonneg_left this E0, mul_le_mul_of_nonneg_left area (show 0 ≤ K * Λ by positivity)]
  have c0 := s0.trans_le low; have r0 := t0.trans_le t; have : 0 < ‖x.1 0 0‖ := by linarith
  have pos : 0 ≤ ψ (-log (‖x.1 0 0‖ ^ 2)) := (pos_of_mul_pos_right (by linarith [log_pos (show 1 < 2 * Λ by linarith)]) E0).le
  grw [t, wide, ← show ‖c‖ / s / (2 * Λ) ≤ ‖x.1 0 0‖ / (Λ * s) by field_simp; linarith, log_div (by positivity) (by positivity)]
  linarith [mul_le_of_le_one_right κ0 (one (-log (‖x.1 0 0‖ ^ 2)))]

end

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {K : Complexify (base n) 1} {c : Chain (base n)} {x : Point 1}

variable (K c x) in
structure Labels : Prop where
  blurred : ∃ b : BlurredBall (base n) (base n), (view c 1).IsSmoothedChain b ∧ Represents K b.toBallForms x
  pos : 0 < c.z ∧ 0 < c.mirror.z ∧ 0 < height x
  ratio : c.mirror.z * (‖x.1 0 0‖ ^ 2 + height x ^ 2) = c.z
  depth_eq : depth c = c.z * log (max (‖x.1 0 0‖ / height x) 1)
  graph : Exact.graphOf K c = slant (x.1 0 0, height x)

theorem exists_labels [NeZero n] [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rot : K.rot = Graph.GraphBandOrders.acting (base n) i) (fixed : c.IsFixed)
    (z : 0 < c.z) (z' : 0 < c.mirror.z) : ∃ x, Labels K c x := by
  obtain ⟨b', q, hb', r'⟩ := Phase.base_points hi two rot _ fixed z z'
  obtain ⟨_, b, hb, -, r⟩ := Classical.epsilon_spec (p := fun q : Point 1 => ∃ κ, Polar.HasLabel K (view c 1) κ q) ⟨q, _, b', hb', rfl, r'⟩
  have len := length_eq hb r; have d := (depth_eq hb r).1
  rw [view_one_mirror_z, Tube.view_z] at len
  refine ⟨_, ⟨b, hb, r⟩, ⟨z, z', len.1⟩, len.2, depth_smul.symm.trans (d.trans (by rw [Tube.view_z])), ?_⟩
  rw [Exact.graphOf, ← len.2, mul_div_cancel_left₀ _ z'.ne', slant, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

variable (K) in
structure IsUnitOf (f : ℂ → ℝ) (g : Test (Fin (base n)) ℝ) : Prop where
  bump : Bump f
  zero : ∫ b, f b = 0
  null : f 0 = 0
  eq : ∃ F : SchwartzMap (Euc (Fin (base n))) ℝ, (∀ v, F v = f (K.e v 0)) ∧ ∫ v, F v = 0 ∧ ∀ c : Chain (base n), c.G g = (view c 1).G (Test.cell F 0 1)

theorem Labels.order (h : Labels K c x) (l : height x ≤ ‖x.1 0 0‖) : depth c = c.z * log (‖x.1 0 0‖ / height x) ∧ spot c = -log (‖x.1 0 0‖ ^ 2) := by
  obtain ⟨z, z', t⟩ := h.pos
  have d0 := t.trans_le l
  have d := h.depth_eq
  rw [max_eq_left ((one_le_div t).2 l)] at d
  refine ⟨d, .trans (congrArg log ?_) (log_inv _)⟩
  rw [d, mul_div_cancel_left₀ _ z.ne', Real.exp_neg, exp_log (by positivity), ← h.ratio]; field_simp

variable (K) in
theorem exists_order {f : ℂ → ℝ} (bump : Bump f) (zero : ∫ b, f b = 0) (null : f 0 = 0) : ∃ g M, IsUnitOf K f g ∧ ∀ ⦃c x⦄, Labels K c x →
    c.G g = c.z * cellGreen 1 0 (f <| · 0) x ∧ (1 / 2 ≤ ‖x.1 0 0‖ → c.G g ≤ M * (depth c + (c.z + c.mirror.z))) := by
  have B : Bump fun v : Vec 1 => f (v 0) := ⟨bump.1.comp (by fun_prop), bump.compact.comp_homeomorph (.funUnique (Fin 1) ℂ)⟩
  have Z := ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ).integral_comp' f).trans zero
  obtain ⟨g, eg⟩ : ∃ g, ∀ c : Chain (base n), c.G g = (view c 1).G (Test.cell (K.schwartz B) 0 1) :=
    ⟨_, fun c => by rw [view, Chain.smul_G]; simp only [← smul_eq_mul (α := ℝ), ← c.G.map_smul, ← c.G.map_sub]; rfl⟩
  obtain ⟨M, slow⟩ : ∃ M, Tempered M f := ⟨_, tempered_of (bump.compact.toSchwartzMap bump.smooth) .id fun j l => Schwartz.le_size (k := 8) _ (by omega)⟩
  obtain ⟨C, C0, green⟩ := Pole.exists_green K
  have M0 := slow.nonneg
  refine ⟨g, C * M + 80 * M, ⟨bump, zero, null, _, fun _ => rfl, K.integral_schwartz B Z, eg⟩, fun c x h => ?_⟩
  obtain ⟨b, hb, r⟩ := h.blurred
  refine ⟨by simpa [← Pi.zero_def, eg] using (r.green_eq hb B Z one_ne_zero 0).2, fun big => ?_⟩
  have := (abs_le.1 (green (F := K.schwartz B) (fun _ => rfl) slow null (K.integral_schwartz B Z) zero hb r)).2
  rw [← eg, view_one_mirror_z, Tube.view_z, ← h.depth_eq] at this
  have sum : ∑' t : Atom 1, f (x.1 0 0 * t 0) ≤ 80 * M := (le_of_abs_le (lattice_sum (a := 1 / 2) one_half_pos fun t =>
    (slow.le _).trans (by grw [norm_mul, ← big]; gcongr <;> simp)).2).trans_eq (by ring)
  linarith [mul_le_mul_of_nonneg_left sum (depth_nonneg c), mul_nonneg (mul_nonneg C0 M0) (depth_nonneg c), mul_nonneg M0 (add_pos h.pos.1 h.pos.2.1).le]

variable (K) in
structure IsStep (Λ : ℝ) (γ : ℂ) (δ r : ℝ) (u : Chain (base n) → ℝ) : Prop where
  unit : ∃ g, u = (·.G g)
  near : ∀ ⦃c x⦄, Labels K c x → 3 * c.mirror.z ≤ 4 * c.z → (Near γ r x → c.z ≤ u c) ∧ (-c.z < 2 * u c → Near γ (Λ * r) x) ∧
    ∀ s ∈ Icc δ r, 2 * Λ * (r / s) ^ 2 * c.z < u c → Near γ (2 * s) x
  pole : ∃ M, ∀ ⦃c x⦄, Labels K c x → 1 / 2 ≤ ‖x.1 0 0‖ → u c ≤ M * (depth c + (c.z + c.mirror.z))
  dot : ∃ f g, IsUnitOf K f g ∧ (∀ b, 1 / 2 ≤ ‖b‖ → f b ≠ 0 → ‖b - γ‖ ≤ δ) ∧ ∃ a ≥ 0, ∀ c : Chain (base n), u c = a * c.G g + (log 2)⁻¹ * c.anomaly 2

variable (K) in
theorem exists_step : ∃ Λ ≥ (1 : ℝ), ∀ ⦃γ δ r⦄, ‖γ‖ ∈ Icc (89 / 100) (28 / 25) → 0 < δ → δ ≤ r → Λ * r ≤ 1 / 200 → ∃ u, IsStep K Λ γ δ r u := by
  obtain ⟨k, k1, newton⟩ := exists_newton
  obtain ⟨A, two⟩ : ∃ A, ∀ c : Chain (base n), c.G A = (log 2)⁻¹ * -c.anomaly 2 := ⟨-(log 2)⁻¹ • _, fun c => by rw [Chain.anomaly, map_smul, smul_eq_mul, neg_mul, mul_neg]⟩
  have eA (c : Chain (base n)) : max (c.G A) 0 = c.z := by rw [two, Chain.z, div_eq_inv_mul, mul_max_of_nonneg _ _ (by positivity), mul_zero]
  refine ⟨20 * k, by linarith, fun γ δ r ⟨lo, hi⟩ δ0 le small => ?_⟩
  have r0 := δ0.trans_le le; have r1 : r ≤ 1 / 200 := by nlinarith
  obtain ⟨f, bump, zero, null, narrow, newton⟩ := newton γ δ δ0 (by linarith) (by linarith)
  obtain ⟨g, M, unit, order⟩ := exists_order K bump zero null
  have e {c x} (h : Labels K c x) : c.G ((40 * π * r ^ 2) • g - A) = 40 * π * r ^ 2 * c.G g - c.z := by
    rw [map_sub, map_smul, show c.G A = c.z by have := eA c; have := h.pos.1; grind]; rfl
  refine ⟨_, ⟨(40 * π * r ^ 2) • g - A, rfl⟩, fun c x h big => ?_, ⟨40 * π * r ^ 2 * M, fun c x h big => by grw [e h, (order h).2 big]; linarith [h.pos.1]⟩,
    f, g, unit, narrow, 40 * π * r ^ 2, by positivity, fun c => by rw [map_sub, map_smul, two, smul_eq_mul]; ring⟩
  obtain ⟨z, z', t⟩ := h.pos
  replace newton := newton x t (le_of_mul_le_mul_left (by linarith [h.ratio]) z')
  rw [e h, (order h).1, show ∀ G, 40 * π * r ^ 2 * (c.z * G) - c.z = (20 * r ^ 2 * (2 * π * G) - 1) * c.z from fun _ => by ring]
  generalize 2 * π * cellGreen 1 0 (f <| · 0) x = G at newton
  have far {s} (l : δ ≤ s) (one : s ≤ 1) (no : ¬Near γ (2 * s) x) : 20 * r ^ 2 * G ≤ 2 * (20 * k) * (r / s) ^ 2 := by
    have s0 := δ0.trans_le l
    grw [(newton s l).2 no, ← sub_nonneg, show 2 * (20 * k) * (r / s) ^ 2 - 20 * r ^ 2 * ((s ^ 2)⁻¹ * k + k) = 20 * r ^ 2 * k * ((s ^ 2)⁻¹ - 1) by ring, one]; simp
  refine ⟨fun near => le_mul_of_one_le_left z.le ?_, not_imp_not.1 fun no => ?_, fun s m => not_imp_not.1 fun no => ?_⟩
  · grw [← (newton r le).1 near, mul_sub, show 20 * r ^ 2 * (5 * r ^ 2)⁻¹ = 4 by field_simp; norm_num]; nlinarith
  · grw [not_lt, far (s := 10 * k * r) (by nlinarith) (by linarith) (no <| ·.mono (by linarith)), show 2 * (20 * k) * (r / (10 * k * r)) ^ 2 = 2 / 5 / k by field_simp; norm_num, k1]
    linarith
  grw [not_lt, far m.1 (by linarith [m.2]) no]; linarith

end FormsAsCovers.Summit.Far.Scales

import Gln.GaussianModel.AllRanks.Values.Defs
import Gln.GaussianModel.AllRanks.Ball.Defs
import Gln.GaussianModel.AllRanks.Ball.ChainOfBalls

noncomputable section

namespace Grand.Value.Analysis
open MeasureTheory Filter Topology Set Ball
open Space (L)

variable {X : Type} [Space X] {Z : Set (V X)} {W Y Y' U : ℕ → C(X, ℝ)} {x : X} {φ ψ : CompactlySupportedFunctions (Space.n X)} {f h : C(X, ℝ)} {ε : ℝ} {O : Set X}

def UniformlyCauchyAt (Y : ℕ → C(X, ℝ)) (x : X) : Prop := ∀ ε > 0, ∀ᶠ k in atTop, ∀ᶠ y in 𝓝 x, ∀ m ≥ k, |Y m y - Y k y| ≤ ε

namespace UniformlyCauchyAt

theorem of_le (a : UniformlyCauchyAt Y x) (b : UniformlyCauchyAt Y' x) (l : ∀ k, ∀ m ≥ k, ∀ y, |U m y - U k y| ≤ |Y m y - Y k y| + |Y' m y - Y' k y|) : UniformlyCauchyAt U x := fun ε e => by
  filter_upwards [a _ (half_pos e), b _ (half_pos e)] with k a b
  filter_upwards [a, b] with y a b m o
  linarith [a m o, b m o, l k m o y]

theorem bounded (a : UniformlyCauchyAt Y x) : ∃ C > 0, ∀ k, 1 + |Y k x| ≤ C := by
  obtain ⟨k, a⟩ := (a 1 one_pos).exists
  obtain ⟨C, c⟩ := IsBoundedUnder.bddAbove_range (f := fun k => 1 + |Y k x|) <| isBoundedUnder_of_eventually_le (a := 2 + |Y k x|) <|
    eventually_atTop.2 ⟨k, fun m o => by linarith [a.self_of_nhds m o, abs_sub_abs_le_abs_sub (Y m x) (Y k x)]⟩
  exact ⟨C, lt_of_lt_of_le (b := 1 + |Y 0 x|) (by positivity) (c ⟨0, rfl⟩), fun k => c ⟨k, rfl⟩⟩

theorem near (a : UniformlyCauchyAt Y x) (e : 0 < ε) : ∀ᶠ y in 𝓝 x, ∀ k, |Y k y - Y k x| ≤ ε := by
  obtain ⟨k, a⟩ := (a (ε / 3) (by positivity)).exists
  filter_upwards [a, (finite_Iic k).eventually_all.2 fun m _ => Metric.tendsto_nhds.1 ((Y m).continuous.tendsto x) (ε / 3) (by positivity)] with y b c m
  simp only [Real.dist_eq, mem_Iic] at c
  obtain o | o := le_total m k
  · linarith [c m o]
  · have := a.self_of_nhds m o; have := b m o; have := c k le_rfl; grind

end UniformlyCauchyAt

theorem mean_apply (φ : CompactlySupportedFunctions (Space.n X)) (h : C(X, ℝ)) (y) : conv (avg φ) h y = ∫ u, φ u * h (tor u + y) := by simp [conv_apply, avg_apply, add_comm]

theorem abs_mean_le (a : ∀ u, |φ u| ≤ ψ u) (b : ∀ x, |f x| ≤ h x) (y) : |conv (avg φ) f y| ≤ conv (avg ψ) h y := by
  rw [mean_apply, mean_apply, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (ψ.integrable_mul (by fun_prop)) (.of_forall fun u => norm_mul_le_of_le (a u) (b _))

theorem abs_mean_sub (a : ∀ u, |φ u| ≤ ψ u) (b : f ≤ h) (y) : |conv (avg φ) h y - conv (avg φ) f y| ≤ conv (avg ψ) h y - conv (avg ψ) f y := by
  simpa using abs_mean_le (f := h - f) (h := h - f) a (fun x => (abs_of_nonneg (sub_nonneg.2 (b x))).le) y

def modulus (φ : CompactlySupportedFunctions (Space.n X)) : CompactlySupportedFunctions (Space.n X) := ⟨⟨fun u => |φ u|, φ.1.2.abs⟩, φ.2.abs⟩

def Misses (φ : CompactlySupportedFunctions (Space.n X)) (Z : Set (V X)) (x : X) : Prop := ∀ u ∈ tsupport φ, ∀ z ∈ Z, tor z ≠ tor u + x

theorem Misses.modulus (m : Misses φ Z x) : Misses (modulus φ) Z x := fun u k => m u (tsupport_comp_subset (g := abs) abs_zero φ k)

theorem misses_far : Misses φ Z far := fun u _ z _ e => zero_ne_far (X := X) (by rw [← tor_add_neg z, e]; simp)

theorem misses_zero (d : Disjoint (tsupport φ) Z) : Misses φ Z 0 := fun u a z b e =>
  d.ne_of_mem a b <| sub_eq_zero.1 <| (L (X := X)).eq_zero <| show tor (u - z) = _ by simp [sub_eq_add_neg, tor_neg, e, zero_eq]

theorem settles (p : HasPoles L Z W) (m : Misses φ Z x) : UniformlyCauchyAt (fun k => conv (avg φ) (W k)) x := by
  obtain ⟨ψ, o, l, s⟩ : ∃ ψ : CompactlySupportedFunctions (Space.n X), ψ.Nonneg ∧ (∀ u ∈ tsupport φ, |φ u| ≤ ψ u) ∧ UniformlyCauchyAt (fun k => conv (avg ψ) (W k)) x := by
    refine IsCompact.induction_on φ.2 (p := fun S => ∃ ψ : CompactlySupportedFunctions (Space.n X), ψ.Nonneg ∧ (∀ u ∈ S, |φ u| ≤ ψ u) ∧ UniformlyCauchyAt (fun k => conv (avg ψ) (W k)) x)
      ⟨0, fun _ => le_rfl, by simp, fun ε e => by simp [e.le]⟩ (fun _ _ k ⟨ψ, o, l, s⟩ => ⟨ψ, o, fun u m => l u (k m), s⟩) ?_ fun u k => ?_
    · rintro _ _ ⟨ψ, o, l, s⟩ ⟨ψ', o', l', s'⟩
      exact ⟨ψ + ψ', fun u => add_nonneg (o u) (o' u), fun u m => m.elim (le_add_of_le_of_nonneg <| l u ·) (fun m _ => le_add_of_nonneg_of_le (o u) (l' u m)) (o' u),
        s.of_le s' fun _ _ _ _ => by simpa [add_sub_add_comm] using abs_add_le ..⟩
    obtain ⟨α, a, z, c⟩ := p.cauchy (m u k)
    obtain ⟨t, o, l⟩ := exists_pos_lt_mul z |φ u|
    let β : CompactlySupportedFunctions (Space.n X) := ⟨⟨α, a.1⟩, a.2⟩
    refine ⟨{v | |φ v| < t * β (v - u)}, mem_nhdsWithin_of_mem_nhds ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using! l)),
      t • β.tr u, fun _ => mul_nonneg o.le (a.3 _), fun _ l => le_of_lt l, fun ε e => ?_⟩
    obtain ⟨k, c⟩ := c _ (div_pos e o)
    filter_upwards [eventually_ge_atTop k] with j i
    filter_upwards [(continuous_const_add (tor u)).continuousAt.eventually c] with y c m r
    have b := abs_mean_le (φ := β) (ψ := β) (f := W m - W j) (h := W m - W k) (fun _ => (abs_of_nonneg (a.3 _)).le)
      (fun x => (abs_of_nonneg (sub_nonneg.2 (p.mono r x))).trans_le (sub_le_sub_left (p.mono i x) _)) (tor u + y)
    rw [mean_apply _ (W m - W k)] at b
    simp only [shift_eq, pt_tor] at c
    simpa [avg_tr, conv_mul, ← mul_sub, abs_of_pos o] using (le_div_iff₀' o).1 (b.trans (c m))
  refine s.of_le s fun k m r y => le_add_of_le_of_nonneg ((abs_mean_sub (fun u => ?_) (p.mono r) y).trans (le_abs_self _)) (abs_nonneg _)
  by_cases z : φ u = 0
  · simpa [z] using o u
  · exact l u (subset_closure z)

theorem exists_above (p : HasPoles L Z W) : ∃ U, HasPoles L Z U ∧ ∀ k x, |W k x| ≤ U k x := by
  refine ⟨fun k => W k + (2 * ‖W 0‖) • 1, ⟨fun k => add_mem (p.mem k) (Submodule.smul_mem _ _ L.one_mem), p.mono.add_const _,
    by simpa [L.Δ_one] using p.bound, by simpa only [add_sub_add_right_eq_sub] using @p.cauchy⟩, fun k x => ?_⟩
  have a : W 0 x ≤ W k x := p.mono k.zero_le x
  have := abs_le_norm (W 0) x
  simp; grind

theorem exists_majorant (p : HasPoles L Z W) (m : Misses φ Z 0) : ∃ b : V X → ℝ, Integrable b ∧ ∀ᵐ u, ∀ k, |φ u * W k (tor u)| ≤ b u := by
  obtain ⟨U, p, l⟩ := exists_above p
  obtain ⟨C, -, c⟩ := (settles p m.modulus).bounded
  let F (k u) := ENNReal.ofReal (modulus φ u * U k (tor u))
  have a (k) : Measurable (F k) := (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable
  have b : ∫⁻ u, ⨆ k, F k u ≠ ⊤ := by
    rw [lintegral_iSup a fun _ _ r u => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (p.mono r _) (abs_nonneg _))]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup_le fun k => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal ((modulus φ).integrable_mul (by fun_prop)) (.of_forall fun u => mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (l ..)))]
    refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (le_trans ?_ (c k)))
    simp [avg_apply]
  refine ⟨_, integrable_toReal_of_lintegral_ne_top (Measurable.iSup a).aemeasurable b, (ae_lt_top (.iSup a) b).mono fun u t k => ?_⟩
  exact (norm_mul_le_of_le (a₁ := φ u) le_rfl (l k _)).trans ((ENNReal.ofReal_le_iff_le_toReal t.ne).1 (le_iSup (F · u) k))

variable (g : Green X)

theorem abs_rad_le {a b : ℝ} (l : ∀ x, |f x| ≤ a + b * h x) (s) : |g.ω s f| ≤ a + b * g.ω s h := by
  have k (f : C(X, ℝ)) (l : ∀ x, f x ≤ a + b * h x) : g.ω s f ≤ a + b * g.ω s h := by simpa [g.one] using (g.pos s).mono (g := f) (h := a • 1 + b • h) (by simpa)
  exact abs_le'.2 ⟨k f fun x => (abs_le'.1 (l x)).1, by simpa using k (-f) fun x => (abs_le'.1 (l x)).2⟩

theorem tendsto_far (d : h ∈ D X) (z : h far = 0) (e : 0 < ε) : ∀ᶠ t in atTop, ‖conv (g.ω t) h‖ ≤ ε := by
  obtain ⟨_, u⟩ := exists_unit X
  obtain ⟨p, m, -, u, -⟩ := u h h _ (half_pos e)
  choose r o s using fun t => g.semi t t
  have k (t) : en (conv (g.ω t) h) = √(g.ω (r t) (conv (Δ h) h)) := by rw [en, Δ_conv _ d, g.even, Ball.mul_apply, ← conv_mul, s, conv_swap]
  have t : Tendsto (fun t => en p * en (conv (g.ω t) h)) atTop (𝓝 0) := by
    simpa [k, z] using ((g.tendsto_top (conv (Δ h) h)).comp (tendsto_atTop_mono (fun t => (le_max_left ..).trans (o t)) tendsto_id)).sqrt.const_mul (en p)
  filter_upwards [t.eventually_le_const (half_pos e)] with t l
  have a := (norm_conv_le (g.ω t) _).trans (mul_le_mul (g.pos t).norm_le u (norm_nonneg _) (by simp [g.one]))
  rw [z, zero_smul, sub_zero, map_sub, conv_comm, g.one] at a
  linarith [norm_conv_Δ m (conv_mem (g.ω t) d), norm_le_insert (conv (Δ p) (conv (g.ω t) h)) (conv (g.ω t) h)]

theorem eventually_far (m : O ∈ 𝓝 far) (e : 0 < ε) : ∀ᶠ t in atTop, ∀ (f : C(X, ℝ)) a, (∀ y ∈ O, |f y| ≤ a) → ∀ y, |conv (g.ω t) f y| ≤ a + ‖f‖ * ε := by
  obtain ⟨h, d, b, z, o⟩ := exists_bump (isClosed_singleton (x := far)) (isOpen_interior (s := O)).isClosed_compl (by simpa [mem_interior_iff_mem_nhds])
  filter_upwards [tendsto_far g d (z.self_of_nhdsSet _ rfl) e] with t l f a k y
  grw [← l, ← abs_le_norm (conv _ h) y, ← le_abs_self (conv _ h y), conv_apply, conv_apply]
  refine abs_rad_le g (fun x => ?_) t
  by_cases i : y + x ∈ interior O
  · exact le_add_of_le_of_nonneg (k _ (interior_subset i)) (mul_nonneg (norm_nonneg _) (b _).1)
  · simpa [o _ i] using le_add_of_nonneg_of_le ((abs_nonneg _).trans (k _ (mem_of_mem_nhds m))) (abs_le_norm f _)

theorem UniformlyCauchyAt.small (c : UniformlyCauchyAt Y x) (l : ∀ k y, |Y k y| ≤ U k y) (e : 0 < ε) :
    ∃ O ∈ 𝓝 x, ∀ᶠ s in atBot, ∀ k, ∀ y ∈ O, |conv (g.ω s) (Y k) y - Y k x| ≤ ε * (1 + |Y k x| + conv (g.ω g.dom.choose) (U k) y) := by
  obtain ⟨N, a, O, b, c⟩ := eventually_prod_iff.1 <| (isBall_zero.tendsto_add (x := 0) (y := x) (by simp) tendsto_fst tendsto_snd).eventually
    (p := fun y => ∀ k, |Y k y - Y k x| ≤ ε) (by simpa using c.near e)
  refine ⟨_, b, (g.dom.choose_spec _ a ε e).mono fun s d k y m => ?_⟩
  let f : C(X, ℝ) := ⟨fun u => max (|Y k (y + u) - Y k x| - ε) 0, by fun_prop⟩
  specialize d f (fun _ => le_max_right ..) fun u i => by simpa [f, add_comm] using c i m k
  have p := abs_rad_le g (f := T y (Y k) - Y k x • 1) (h := f) (a := ε) (b := 1) (fun u => by simp [f]; grind) s
  have q := abs_rad_le g (f := f) (h := T y (U k)) (a := |Y k x|) (b := 1) (fun u => by have := l k (y + u); simp [f]; grind) g.dom.choose
  simp only [map_sub, map_smul, g.one, smul_eq_mul, mul_one, one_mul, ← conv_apply] at p q
  nlinarith [(abs_le.1 q).2]

theorem bounded_means (p : HasPoles L Z W) (o : ∀ k y, 0 ≤ conv (avg φ) (W k) y) (s) : ∃ M, ∀ k y, conv (g.ω s) (conv (avg φ) (W k)) y ≤ M := by
  have c := settles p (misses_far (φ := φ))
  have d (s t) : ∃ C, ∀ k y, |conv (g.ω s) (conv (avg φ) (W k)) y - conv (g.ω t) (conv (avg φ) (W k)) y| ≤ C := by
    wlog l : s ≤ t generalizing s t
    · simpa only [abs_sub_comm] using this t s (le_of_not_ge l)
    obtain ⟨C, b⟩ := p.bound
    refine ⟨C * ‖pot (avg φ ⊚ (g.ω s - g.ω t))‖, fun k y => ?_⟩
    have i := isPot_laplacian_of_mem_domain (p.mem k)
    have e := laplacian_apply_potential ((g.good l).linked φ) (T_mem y i.mem)
    rw [Δ_T y i.mem, i.eq] at e
    have := (abs_apply_le _ (norm_T_le (-y) (pot (avg φ ⊚ (g.ω s - g.ω t))))).trans (mul_le_mul_of_nonneg_right (b k) (norm_nonneg _))
    rwa [e, mul_swap, ← conv_apply, conv_mul, map_sub, mul_swap] at this
  generalize e : (fun k => conv (avg φ) (W k)) = Y at c
  simp only [congrFun e] at o d ⊢
  obtain ⟨O, m, a⟩ := c.small g (fun k y => (abs_of_nonneg (o k y)).le) one_half_pos
  generalize g.dom.choose = r at a
  obtain ⟨s', a⟩ := a.exists
  obtain ⟨t, b⟩ := (eventually_far g m one_half_pos).exists
  obtain ⟨t', -, e⟩ := g.semi t r
  obtain ⟨B, -, c⟩ := c.bounded
  choose C d using d
  replace d (s t k y) := (abs_le.1 (d s t k y)).2
  have q (k y) := abs_of_nonneg ((g.pos r).conv (o k) y)
  refine ⟨2 * (3 * B + 2 * C r s' + C r t') + C s r, fun k y => ?_⟩
  specialize b (conv (g.ω r) (Y k)) (3 * B + 2 * C r s') fun y m => by linarith [q k y, (abs_le.1 (a k y m)).2, c k, d r s' k y, le_abs_self (Y k far)]
  rw [← conv_mul, e] at b
  have := Ball.norm_le fun y => show |conv (g.ω r) (Y k) y| ≤ 3 * B + 2 * C r s' + C r t' + ‖conv (g.ω r) (Y k)‖ / 2 by linarith [q k y, (abs_le.1 (b y)).2, d r t' k y]
  linarith [d s r k y, q k y, abs_le_norm (conv (g.ω r) (Y k)) y]

def Dominated (Y : ℕ → C(X, ℝ)) : Prop := ∃ U : ℕ → C(X, ℝ), (∀ k y, |Y k y| ≤ U k y) ∧ ∀ s, ∃ M, ∀ k y, conv (g.ω s) (U k) y ≤ M

theorem dominated (p : HasPoles L Z W) (φ) : Dominated g fun k => conv (avg φ) (W k) :=
  have ⟨_, p, l⟩ := exists_above p
  have b (k) := abs_mean_le (φ := φ) (ψ := modulus φ) (fun _ => le_rfl) (l k)
  ⟨_, b, bounded_means g p fun k y => (abs_nonneg _).trans (b k y)⟩

namespace Dominated
variable {g}

theorem sub : Dominated g Y → Dominated g Y' → Dominated g fun k => Y k - Y' k := fun ⟨U, a, b⟩ ⟨U', a', b'⟩ =>
  ⟨U + U', fun k y => (abs_sub ..).trans (add_le_add (a k y) (a' k y)), fun s =>
    have ⟨M, b⟩ := b s
    have ⟨M', b'⟩ := b' s
    ⟨M + M', fun k y => by simpa using add_le_add (b k y) (b' k y)⟩⟩

theorem bounded (d : Dominated g Y) (s) : ∃ M, ∀ k, ‖conv (g.ω s) (Y k)‖ ≤ M :=
  have ⟨U, a, b⟩ := d
  (b s).imp fun M b k => Ball.norm_le fun y => le_trans
    (by simpa [conv_apply] using abs_rad_le g (f := T y (Y k)) (h := T y (U k)) (a := 0) (b := 1) (by simp [a]) s) (b k y)

theorem bot (d : Dominated g Y) (c : UniformlyCauchyAt Y x) (e : 0 < ε) : ∃ O ∈ 𝓝 x, ∀ᶠ s in atBot, ∀ k, ∀ y ∈ O, |conv (g.ω s) (Y k) y - Y k x| ≤ ε := by
  obtain ⟨U, a, b⟩ := d
  obtain ⟨M, b⟩ := b g.dom.choose
  obtain ⟨B, -, l⟩ := c.bounded
  obtain ⟨δ, p, q⟩ := exists_pos_mul_lt e (B + M)
  obtain ⟨O, m, c⟩ := c.small g a p
  exact ⟨O, m, c.mono fun s c k y m => by grw [c k y m, l, b, mul_comm, q]⟩

theorem top (d : Dominated g Y) (c : UniformlyCauchyAt Y far) (z : ∀ k, Y k far = 0) (e : 0 < ε) : ∃ᶠ t in atTop, ∀ k, |g.ω t (Y k)| ≤ ε := by
  obtain ⟨O, m, a⟩ := d.bot c (half_pos e)
  obtain ⟨s, a⟩ := a.exists
  obtain ⟨M, b⟩ := d.bounded s
  obtain ⟨δ, p, q⟩ := exists_pos_mul_lt (half_pos e) M
  refine frequently_atTop.2 fun t₀ => ?_
  obtain ⟨t, l, o⟩ := ((eventually_far g m p).and (eventually_ge_atTop t₀)).exists
  obtain ⟨r, i, e⟩ := g.semi t s
  refine ⟨r, by grind, fun k => ?_⟩
  grw [← e, Ball.mul_apply, ← conv_zero, l _ (ε / 2) (by simpa [z] using a k), b, q, add_halves]

end Dominated
end Grand.Value.Analysis

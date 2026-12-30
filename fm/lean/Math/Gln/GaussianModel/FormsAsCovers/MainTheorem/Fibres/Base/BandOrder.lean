import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.Defs

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover FormsAsCovers.Cover.GraphMeasures Filter Topology NumberField Real
open GaussianFoundations.Ideles (Place)

variable {Y : GaussianFoundations.Flow} {P : Type} {θ φ ψ : Y → ℝ} {r s a b M : ℝ}

theorem mild_of_le (m : ψ ∈ mild Y) (l : ∀ y, |θ y| ≤ |ψ y|) : θ ∈ mild Y := m.imp fun _ k y => (l y).trans (k y)

theorem mild_of_compact (c : Continuous θ) (k : HasCompactSupport θ) : θ ∈ mild Y :=
  ((k.mul_right (f' := fun y => (exp (Y.pos y / 2 - |Y.pos y|))⁻¹)).exists_bound_of_continuous (c.mul (by fun_prop (disch := simp)))).imp fun _ l y =>
    (mul_inv_le_iff₀ (exp_pos _)).1 (by simpa using l y)

theorem _root_.FormsAsCovers.Period.Profile.mild (h : Profile ψ) : ψ ∈ mild Y := mild_of_compact h.2 h.3

theorem exists_mild (m : θ ∈ mild Y) : ∃ M > 0, ∀ y, |θ y| ≤ M * exp (Y.pos y / 2 - |Y.pos y|) :=
  let ⟨M, l⟩ := m; ⟨max M 1, by positivity, fun y => (l y).trans (by gcongr; simp)⟩

theorem mem_mild_of_weightDominated (m : θ ∈ weightDominated Y 2) : θ ∈ mild Y := by
  obtain ⟨W, w, l⟩ := m
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (w.mono (r := -1 / 2) (by norm_num)).le (w.mono (r := 3 / 2) (by norm_num)).le
  refine ⟨max A B, fun y => (l y).trans ?_⟩
  obtain e | e := abs_choice (Y.pos y)
  · grw [a, e, ← le_max_left]; ring_nf; rfl
  · grw [b, e, ← le_max_right]; ring_nf; rfl

theorem mild_move (m : θ ∈ mild Y) (σ : Y) : (fun y => θ (y * σ)) ∈ mild Y := by
  obtain ⟨M, _, l⟩ := exists_mild m
  refine ⟨M * exp (2 * |Y.pos σ|), fun y => (l _).trans ?_⟩
  rw [mul_assoc, ← exp_add, Y.pos_mul]; gcongr _ * exp ?_; grind only [abs, max_def]

theorem _root_.FormsAsCovers.Period.Profile.right (h : Profile ψ) (σ : Y) : Profile fun y => ψ (y * σ) :=
  ⟨fun _ => h.1 _, h.2.comp (by fun_prop), h.3.comp_homeomorph (.mulRight σ)⟩

theorem Early.move (h : Early r θ) (σ : Y) : Early (r - Y.pos σ) fun y => θ (y * σ) :=
  ⟨h.1.comp (by fun_prop), mild_move h.2 σ, fun l => h.3 (by rw [Y.pos_mul]; linarith)⟩

theorem Early.mono (h : Early r θ) (l : s ≤ r) : Early s θ := ⟨h.1, h.2, (h.3 <| ·.trans l)⟩

theorem Early.shift (h : Early r θ) (s : ℝ) : Early (r + s) (Y.shift (Y.real s) θ) := (h.move _).mono (by simp)

variable {n : ℕ} [HasField n] {ℓ ε : ℝ}

variable (Y n) in
def plateau (ℓ ε : ℝ) (y : Y) : ℝ := exp (Y.pos y) / fdeg n * Graph.Base.cut 1 ((Y.pos y - ℓ) / ε)

theorem plateau_zero (e : 0 < ε) {y} (l : 2 * ε ≤ |Y.pos y - ℓ|) : plateau Y n ℓ ε y = 0 :=
  mul_eq_zero_of_right _ (Link.cut_eq_zero (by rw [abs_div, abs_of_pos e, le_div_iff₀ e]; linarith))

theorem profile_plateau (e : 0 < ε) : Profile (plateau Y n ℓ ε) :=
  ⟨fun _ => mul_nonneg (by positivity) (Link.cut_nonneg ..), by unfold plateau; fun_prop, .intro (isCompact_abs_pos_sub_le (2 * ε) ℓ) fun _ l => plateau_zero e (le_of_not_ge l)⟩

theorem early_plateau (e : 0 < ε) : Early (ℓ - 2 * ε) (plateau Y n ℓ ε) :=
  ⟨(profile_plateau e).2, (profile_plateau e).mild, fun _ => plateau_zero e (le_abs.2 (.inr (by linarith)))⟩

variable [IsPrincipalIdealRing (𝓞 (Fld n))] {c : P → Chain n} {τ : P → (Y → ℝ) →ₗ[ℝ] ℝ} {𝔭 : Place (Fld n)} {p : P}

variable (c τ) in
structure Lies : Prop where
  fixed (p : P) : (c p).IsFixed
  nonneg (p : P) {θ : Y → ℝ} : θ ∈ mild Y → 0 ≤ θ → 0 ≤ τ p θ
  plain (p : P) {W : ℝ → ℝ} : Continuous W → W ∘ Y.pos ∈ mild Y → τ p (W ∘ Y.pos) = band (c p) (turn n W)

theorem Graphs.lies [Limit.Divisors P] {Fr : _ → Y} (G : Graphs Fr c) (f : ∀ p, (c p).IsFixed) : Lies c G.order := ⟨f, G.nonneg, G.plain⟩

theorem Lies.mono (h : Lies c τ) (a : φ ∈ mild Y) (b : ψ ∈ mild Y) (l : φ ≤ ψ) : τ p φ ≤ τ p ψ := by simpa using h.nonneg p (sub_mem b a) (sub_nonneg.2 l)

theorem Lies.abs_le (h : Lies c τ) (m : ψ ∈ mild Y) (l : ∀ y, |θ y| ≤ ψ y) : |τ p θ| ≤ τ p ψ :=
  have k := mild_of_le m fun y => (l y).trans (le_abs_self _)
  abs_le'.2 ⟨h.mono k m (le_of_abs_le <| l ·), (map_neg ..).ge.trans (h.mono (neg_mem k) m fun y => (neg_le_abs _).trans (l y))⟩

variable [NeZero n] [IsGauss (Fld n)] [RankOne n]

theorem leg_nonneg (c : P → Chain n) (𝔭 p) : 0 ≤ leg c 𝔭 p := mul_nonneg ((c p).zFin_nonneg _) GraphBandOrders.step_pos.le

theorem special_nonneg (c : P → Chain n) (𝔭 p) : 0 ≤ special c 𝔭 p := le_min (leg_nonneg ..) (leg_nonneg ..)

theorem sharp_of_leg (l : 0 < leg c 𝔭 p) : (c p).z = 0 := GraphBandOrders.sharp_of_pos (pos_of_mul_pos_left l GraphBandOrders.step_pos.le)

variable (n) in
theorem exists_bandOrder_le : ∃ C > 0, ∀ {c : Chain n}, c.IsFixed → ∀ {f a} (s), 0 ≤ a → (∀ σ, graph c σ * f σ ≤ a * exp (-|σ - s| / 8)) → band c f ≤ C * a := by
  have sum := (summable_exp_abs (c := -1 / 16) (by norm_num)).mul_left (exp 1)
  refine ⟨_, sum.tsum_pos (fun _ => by positivity) 0 (by positivity), fun {c} fix f a s pos l => ?_⟩
  rw [band, ← tsum_subtype_eq_of_support_subset (f := fun σ => graph c σ * f σ) (s := {σ | graph c σ ≠ 0}) fun _ => left_ne_zero_of_mul]
  refine tsum_le_of_sum_le' (by positivity) fun I => ?_
  grw [← sum.sum_le_tsum (I.image fun σ => ⌊2 * (σ.1 - s)⌋) fun _ _ => by positivity, Finset.sum_image fun a _ b _ e =>
    Subtype.ext (GraphBandOrders.graph_apart fix a.2 b.2 (by have := Int.abs_sub_lt_one_of_floor_eq_floor e; clear * - this; grind)), Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ => (l σ).trans ?_
  have x := Int.floor_le (2 * (σ.1 - s)); have y := Int.lt_floor_add_one (2 * (σ.1 - s))
  rw [mul_comm, ← exp_add]; gcongr exp ?_ * _; clear * - x y; grind

variable (n) in
def apart : ℝ := (exists_bandOrder_le n).choose * fdeg n

theorem apart_pos : 0 < apart n := mul_pos (exists_bandOrder_le n).choose_spec.1 Link.field_degree_pos

namespace Lies
variable (h : Lies c τ)
include h

theorem eq_zero (m : θ ∈ mild Y) (no : ¬IsFinite (c p)) : τ p θ = 0 := by
  obtain ⟨M, _, l⟩ := exists_mild m
  have w : (fun t => M * exp (t / 2 - |t|)) ∘ Y.pos ∈ mild Y := ⟨M, fun _ => (abs_of_pos (by dsimp; positivity)).le⟩
  exact abs_nonpos_iff.1 ((h.abs_le w l).trans_eq ((h.plain p (by fun_prop) w).trans (Link.band_eq_zero_of_not_isFinite (h.1 p) no _)))

theorem order_plateau (e : 0 < ε) (small : ε ≤ 1 / 8) {t} (g : graph (c p) (-t) ≠ 0) (near : |t - ℓ| ≤ ε) : τ p (plateau Y n ℓ ε) = graph (c p) (-t) := by
  have d := Link.field_degree_pos (n := n)
  have val (σ) : turn n (fun t => exp t / fdeg n * Graph.Base.cut 1 ((t - ℓ) / ε)) σ = Graph.Base.cut 1 ((-σ - ℓ) / ε) := by rw [turn, exp_neg]; field_simp
  refine (h.plain p (W := fun t => exp t / fdeg n * Graph.Base.cut 1 ((t - ℓ) / ε)) (by fun_prop) (profile_plateau e).mild).trans
    ((tsum_eq_single (-t) fun σ ne => mul_eq_zero.2 (or_iff_not_imp_left.2 fun g' => (val σ).trans (Link.cut_eq_zero ?_))).trans ?_)
  · have := mt (GraphBandOrders.graph_apart (h.1 p) g' g) ne
    rw [abs_div, abs_of_pos e, le_div_iff₀ e]; clear * - this near small; grind
  rw [val, Link.cut_eq_one (by simpa [abs_div, abs_of_pos e, div_le_one e]), mul_one]

theorem abs_le_of (m : θ ∈ mild Y) {ρ : ℝ → ℝ} (co : Continuous ρ) (l : ∀ y, |θ y| ≤ ρ (Y.pos y)) (pos : 0 ≤ a) (s)
    (k : ∀ t, graph (c p) (-t) * (exp (-t) * ρ t) ≤ a * exp (-|t - s| / 8)) : |τ p θ| ≤ apart n * a := by
  obtain ⟨M, _, le⟩ := exists_mild m
  have w : (fun t => min (ρ t) (M * exp (t / 2 - |t|))) ∘ Y.pos ∈ mild Y := ⟨M, fun y =>
    (abs_of_nonneg ((abs_nonneg _).trans (le_min (l y) (le y)))).trans_le (min_le_right ..)⟩
  rw [apart, mul_assoc]
  refine (h.abs_le w fun y => le_min (l y) (le y)).trans ((h.plain p (by fun_prop) w).trans_le
    ((exists_bandOrder_le n).choose_spec.2 (h.1 p) (-s) (by positivity) (neg_surjective.forall.2 fun t => ?_)))
  have := graph_nonneg (c p) (-t)
  grw [turn, neg_neg, min_le_left, neg_sub_neg, abs_sub_comm, mul_assoc _ a, ← k]; linarith

theorem early_le (e : Early (r + 1) θ) (le : ∀ y, |θ y| ≤ M) (l : exp (-r) * leg c 𝔭 p < leg (fun p => (c p).fieldMirror) 𝔭 p) :
    |τ p θ| ≤ apart n * (M * exp (-r) * leg c 𝔭 p) := by
  have := (abs_nonneg _).trans (le 1); have := leg_nonneg c 𝔭 p
  refine h.abs_le_of e.2 (ρ := fun t => M * max 0 (min 1 (t - r))) (by fun_prop) (fun y => ?_) (by positivity) r fun t => ?_
  · obtain k | k := le_total (Y.pos y) (r + 1)
    · rw [e.3 k, abs_zero]; positivity
    · simpa [min_eq_left (le_sub_iff_add_le'.2 k)] using le y
  obtain k | k := le_total t r
  · rw [max_eq_left (min_le_of_right_le (sub_nonpos.2 k))]; simp only [mul_zero]; positivity
  have g : graph (c p) (-t) ≤ leg c 𝔭 p := ((graph_le (h.1 p) 𝔭 (-t)).resolve_right fun (eq : exp _ * leg (fun p => (c p).fieldMirror) 𝔭 p = leg c 𝔭 p) => l.not_ge (by
    rw [← eq, ← mul_assoc, ← exp_add]; exact le_mul_of_one_le_left (leg_nonneg ..) (one_le_exp (by linarith)))).trans (min_le_left ..)
  have : exp (-t) ≤ exp (-r) * exp (-|t - r| / 8) := by rw [← exp_add, abs_of_nonneg (sub_nonneg.2 k), exp_le_exp]; linarith
  grw [g, min_le_left, this, max_eq_right zero_le_one]; linarith

theorem exists_corner (m : θ ∈ mild Y) {A : Set ℝ} (closed : IsClosed A) (zero : ∀ y, θ y ≠ 0 → Y.pos y ∈ A) : ∀ᶠ k : ℝ in atTop, ∀ 𝔭 p, 0 < leg c 𝔭 p →
    k * special c 𝔭 p < |τ p θ| → ∃ t ∈ A, graph (c p) (-t) ≠ 0 ∧ exp t * leg (fun p => (c p).fieldMirror) 𝔭 p = leg c 𝔭 p := by
  obtain ⟨M, _, le⟩ := exists_mild m
  filter_upwards [eventually_ge_atTop (apart n * M)] with k big 𝔭 p pos
  contrapose!; intro no
  have z := special_nonneg c 𝔭 p
  have one : {t | graph (c p) (-t) ≠ 0 ∧ exp t * leg (fun p => (c p).fieldMirror) 𝔭 p = leg c 𝔭 p}.Subsingleton := fun _ a _ b =>
    exp_injective (mul_right_cancel₀ (right_ne_zero_of_mul (a.2 ▸ pos).ne') (a.2.trans b.2.symm))
  obtain ⟨ρ, off, on, range⟩ := exists_continuous_zero_one_of_isClosed one.isClosed closed (Set.disjoint_right.2 fun t a b => no t a b.1 b.2)
  grw [← big, mul_assoc]
  refine h.abs_le_of m (ρ := fun t => ρ t * (M * exp (t / 2 - |t|))) (by fun_prop) (fun y => ?_) (by positivity) 0 fun t => ?_
  · obtain e | e := eq_or_ne (θ y) 0
    · have := (range (Y.pos y)).1; rw [e, abs_zero]; positivity
    · simpa [on (zero y e)] using le y
  obtain g | g := eq_or_ne (graph (c p) (-t)) 0
  · rw [g, zero_mul]; positivity
  obtain l | e := (graph_le (h.1 p) 𝔭 (-t))
  swap; rw [off ⟨g, by simpa [leg] using e⟩]; simp; positivity
  have : graph (c p) (-t) ≤ exp (max t 0) * special c 𝔭 p := l.trans <| by
    rw [special, Pi.inf_apply, mul_min_of_nonneg _ _ (exp_pos _).le]
    exact min_le_min (le_mul_of_one_le_left pos.le (by simp)) (mul_le_mul_of_nonneg_right (by simp) (leg_nonneg (fun p => (c p).fieldMirror) ..))
  have := (range t).1
  grw [‹graph _ _ ≤ _›, (range t).2, ← show max t 0 + -t + (t / 2 - |t|) ≤ -|t - 0| / 8 by clear * -; grind, exp_add, exp_add]; linarith

theorem exists_min_le (m : θ ∈ mild Y) (m' : ψ ∈ mild Y) (lt : a < b) (x : ∀ y, θ y ≠ 0 → |Y.pos y - s| ≤ a) (y : ∀ y, ψ y ≠ 0 → b ≤ |Y.pos y - s|) :
    ∀ᶠ k : ℝ in atTop, ∀ 𝔭 p, 0 < leg c 𝔭 p → k * special c 𝔭 p < |τ p θ| → |τ p ψ| ≤ k * special c 𝔭 p := by
  filter_upwards [h.exists_corner m (A := {t | |t - s| ≤ a}) (isClosed_le (by fun_prop) (by fun_prop)) x,
    h.exists_corner m' (A := {t | b ≤ |t - s|}) (isClosed_le (by fun_prop) (by fun_prop)) y] with k x y 𝔭 p pos l
  by_contra! l'
  obtain ⟨⟨t, i, -, e⟩, t', j, -, e'⟩ := And.intro (x 𝔭 p pos l) (y 𝔭 p pos l')
  obtain rfl := exp_injective (mul_right_cancel₀ (right_ne_zero_of_mul (e ▸ pos).ne') (e.trans e'.symm))
  exact lt.not_ge (le_trans j i)

def deep (𝔭 : Place (Fld n)) (σ : Y) : Filter P where
  sets := {A | ∃ φ k, Profile φ ∧ 0 < φ σ ∧ ∀ p, 0 < leg c 𝔭 p → k * leg c 𝔭 p < τ p φ → p ∈ A}
  univ_sets := let ⟨φ, k, l, z⟩ := exists_continuous_nonneg_pos σ; ⟨φ, 0, ⟨l, φ.2, k⟩, (l σ).lt_of_ne' z, by simp⟩
  sets_of_superset := fun ⟨φ, k, a, b, h⟩ l => ⟨φ, k, a, b, fun p x y => l (h p x y)⟩
  inter_sets := fun ⟨φ, k, a, b, x⟩ ⟨φ', k', a', b', y⟩ =>
    have m : Profile (φ ⊓ φ') := ⟨fun _ => le_min (a.1 _) (a'.1 _), a.2.inf a'.2, a.3.inf a'.3⟩
    ⟨_, max k k', m, lt_min b b', fun p z l => ⟨x p z (by grw [← h.mono m.mild a.mild inf_le_left, le_max_left k k']; exact l),
      y p z (by grw [← h.mono m.mild a'.mild inf_le_right, le_max_right k k']; exact l)⟩⟩

theorem deep_corner (𝔭) (σ : Y) {ε : ℝ} (e : 0 < ε) : ∀ᶠ p in h.deep 𝔭 σ, 0 < leg c 𝔭 p ∧
    ∃ t, |t - Y.pos σ| ≤ ε ∧ graph (c p) (-t) ≠ 0 ∧ exp t * leg (fun p => (c p).fieldMirror) 𝔭 p = leg c 𝔭 p := by
  have sub (y) (z : max (ε - |Y.pos y - Y.pos σ|) 0 ≠ 0) : |Y.pos y - Y.pos σ| ≤ ε := le_of_lt (by simpa using z)
  have a : Profile fun y => max (ε - |Y.pos y - Y.pos σ|) 0 := ⟨by simp, by fun_prop, .of_support_subset_isCompact (isCompact_abs_pos_sub_le ε _) sub⟩
  obtain ⟨k, x, _⟩ := ((h.exists_corner a.mild (A := {t | |t - Y.pos σ| ≤ ε}) (isClosed_le (by fun_prop) (by fun_prop)) sub).and (eventually_ge_atTop 0)).exists
  exact ⟨_, k, a, by simpa, fun p z l => ⟨z, x 𝔭 p z (by grw [← le_abs_self, special, Pi.inf_apply, inf_le_left]; exact l)⟩⟩

theorem deep_finite (𝔭) (σ : Y) : ∀ᶠ p in h.deep 𝔭 σ, 0 < leg c 𝔭 p ∧ IsFinite (c p) :=
  (h.deep_corner 𝔭 σ one_pos).mono fun p ⟨z, _, _, g, _⟩ => ⟨z, isFinite_of_graph (h.1 p) g⟩

theorem deep_lt (𝔭) {σ} (a : Profile φ) (pos : 0 < φ σ) (k : ℝ) : ∀ᶠ p in h.deep 𝔭 σ, k * (c p).zFin 𝔭 < τ p φ :=
  ⟨φ, k / step 𝔭, a, pos, fun p _ => lt_of_eq_of_lt (by have : 0 < step 𝔭 := GraphBandOrders.step_pos; rw [leg]; field_simp)⟩

theorem deep_le (𝔭) {σ} (e : Early r θ) (l : Y.pos σ < r) : ∀ᶠ k : ℝ in atTop, ∀ᶠ p in h.deep 𝔭 σ, |τ p θ| ≤ k * (c p).zFin 𝔭 := by
  obtain ⟨k, x, _⟩ := ((h.exists_corner e.2 (isClosed_Ici (a := r)) fun _ z => le_of_not_ge (mt e.3 z)).and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (k * step 𝔭)] with m big
  filter_upwards [h.deep_corner 𝔭 σ (half_pos (sub_pos.2 l))] with p ⟨z, t, i, _, eq⟩
  have := (c p).zFin_nonneg 𝔭
  refine le_trans (le_of_not_gt fun l' => ?_) (show k * special c 𝔭 p ≤ _ by grw [special, Pi.inf_apply, inf_le_left, ← big, leg]; linarith)
  obtain ⟨t', j : r ≤ t', -, eq'⟩ := x 𝔭 p z l'
  obtain rfl := exp_injective (mul_right_cancel₀ (right_ne_zero_of_mul (eq ▸ z).ne') (eq.trans eq'.symm))
  linarith [le_of_abs_le i]

end Lies
end FormsAsCovers.Summit.Cover

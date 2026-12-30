import Gln.GaussianModel.FormsAsCovers.Cover.Base.SpecialFibre
import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.InfiniteSecondLeg

noncomputable section

namespace FormsAsCovers.Cover.GraphMeasures
open Grand Grand.Limit FormsAsCovers.Graph NumberField Real Filter

variable {P : Type} [Divisors P] {n : ℕ} [HasField n] {W : ℝ → ℝ} {c : P → Chain n}

def flats (S : Set P) : Submodule ℝ (P → ℝ) where
  carrier := {u | FlatOn S u}
  zero_mem' := .zero
  add_mem' := fun ⟨_, _, a, b, e⟩ ⟨_, _, c, d, f⟩ => ⟨_, _, a.add c, b.add d, fun p m => by constructor <;> dsimp <;> linarith [e p m, f p m]⟩
  smul_mem' := fun t _ ⟨_, _, a, b, e⟩ => (le_total 0 t).elim (fun l => ⟨_, _, a.const_mul l, b.const_mul l, fun p m => by have := e p m; dsimp; grind⟩)
    fun l => ⟨_, _, b.const_mul (neg_nonneg.2 l), a.const_mul (neg_nonneg.2 l), fun p m => by have := e p m; dsimp; grind⟩

variable (n) in
def turn (W : ℝ → ℝ) (σ : ℝ) : ℝ := fdeg n * exp σ * W (-σ)

theorem Late.turn_le (h : Late 2 W) : ∃ M ≥ 0, ∀ σ, 0 ≤ turn n W σ ∧ turn n W σ ≤ M * exp (σ / 2 - 3 / 2 * |σ|) := by
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro h.le (h.mono (r := -1) (by norm_num)).le
  refine ⟨fdeg n * max |A| |B|, by positivity, fun σ => ⟨mul_nonneg (by positivity) (h.2 _), ?_⟩⟩
  obtain e | e := abs_choice σ
  · grw [turn, a, e, ← le_max_left, ← le_abs_self A, mul_mul_mul_comm, ← exp_add]; ring_nf; rfl
  · grw [turn, b, e, ← le_max_right, ← le_abs_self B, mul_mul_mul_comm, ← exp_add]; ring_nf; rfl

theorem hasSum_swap {f : ℕ → ℝ → ℝ} {u : ℕ → ℝ} (pos : ∀ j σ, 0 ≤ f j σ) (h : ∀ j, HasSum (f j) (u j)) (s : Summable u) :
    (∀ σ, Summable (f · σ)) ∧ HasSum (fun σ => ∑' j, f j σ) (∑' j, u j) := by
  have k : Summable f.uncurry := (summable_prod_of_nonneg fun _ => pos ..).2 ⟨(h · |>.summable), s.congr (h · |>.tsum_eq.symm)⟩
  exact ⟨k.prod_symm.prod_factor, (k.hasSum.prod_fiberwise h).tsum_eq ▸
    ((Equiv.prodComm ..).hasSum_iff.2 k.hasSum).prod_fiberwise fun σ => (k.prod_symm.prod_factor σ).hasSum⟩

theorem convex_tsum {H : ℕ → P → ℝ} {a M : ℕ → ℝ} (h : ∀ j, IsConvex (H j)) (s : ∀ j, SizeLE (H j) (M j)) (pos : ∀ j, 0 ≤ a j) {A b : ℝ} (b0 : 0 < b)
    (l : ∀ j, a j * M j ≤ A * exp (j * -b)) : IsConvex (fun p => ∑' j, a j * H j p) ∧ ∀ p, Summable fun j => a j * H j p :=
  have geo := (summable_exp_nat_mul_iff.2 (neg_neg_of_pos b0)).mul_left A
  have size (j) := ((s j).const_mul (pos j)).mono (l j)
  ⟨.tsum (fun j => (h j).const_mul (pos j)) size geo, fun p => (geo.mul_right _).of_norm_bounded (size · p)⟩

variable [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [RankOne n]

variable (n) in
theorem Late.exists_bandOrder_le (h : Late 2 W) : ∃ C > 0, ∀ c : Chain n, c.IsFixed → ∀ a ≥ 0, (∀ σ, W (-σ) ≠ 0 → graph c σ ≤ a) → band c (turn n W) ≤ C * a := by
  obtain ⟨⟨K, _, k⟩, C, _, sum⟩ := And.intro (h.turn_le (n := n)) (GraphBandOrders.exists_sum_le n)
  refine ⟨K * C + 1, by positivity, fun c f a p l => ?_⟩
  rw [band, ← tsum_subtype_eq_of_support_subset (f := fun σ => graph c σ * turn n W σ) (s := {σ | graph c σ ≠ 0}) fun _ => left_ne_zero_of_mul]
  refine tsum_le_of_sum_le' (by positivity) fun s => (Finset.sum_le_sum (g := fun σ => K * a * rexp (-|σ.1|)) fun σ _ => ?_).trans ?_
  · by_cases z : W (-σ) = 0
    · rw [turn, z, mul_zero, mul_zero]; positivity
    refine (mul_le_mul (l σ z) (k σ).2 (k σ).1 p).trans ?_
    rw [← mul_assoc, mul_comm a]; gcongr; linarith [le_abs_self σ.1]
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum c f s) (by positivity)).trans (by linarith)

theorem graph_le {c : Chain n} (f : c.IsFixed) (𝔭 σ) : graph c σ ≤ min (c.zFin 𝔭 * step 𝔭) (exp (-σ) * (c.fieldMirror.zFin 𝔭 * step 𝔭)) ∨
    exp (-σ) * (c.fieldMirror.zFin 𝔭 * step 𝔭) = c.zFin 𝔭 * step 𝔭 := (le_or_gt ..).imp_right fun l => by
  have := c.zFin_nonneg 𝔭; have := c.fieldMirror.zFin_nonneg 𝔭; have : 0 < step 𝔭 := GraphBandOrders.step_pos
  linarith [(GraphBandOrders.graph_mass f (l.trans_le' (by positivity)).ne' 𝔭).2 l]

theorem Late.exists_meet (h : Late 2 W) (𝔭) : ∃ C ≥ 1, ∀ c : Chain n, c.IsFixed → min (c.zFin 𝔭 * step 𝔭) (band c (turn n W)) ≤ C * (c.fieldMirror.zFin 𝔭 * step 𝔭) := by
  obtain ⟨⟨C, _, le⟩, r, zero⟩ := And.intro (h.exists_bandOrder_le n) (eventually_atTop.1 h.zero)
  have st : 0 < step 𝔭 := GraphBandOrders.step_pos
  refine ⟨max 1 (max (rexp r) (C * rexp r)), le_sup_left, fun c f => ?_⟩
  have := c.fieldMirror.zFin_nonneg 𝔭
  obtain l | l := le_or_gt (c.zFin 𝔭 * step 𝔭) (rexp r * (c.fieldMirror.zFin 𝔭 * step 𝔭))
  · exact min_le_of_left_le (l.trans (by gcongr; simp))
  refine min_le_of_right_le ((le c f (rexp r * (c.fieldMirror.zFin 𝔭 * step 𝔭)) (by positivity) fun σ ne => ?_).trans (by rw [← mul_assoc]; gcongr; simp))
  have near : rexp (-σ) * (c.fieldMirror.zFin 𝔭 * step 𝔭) ≤ rexp r * (c.fieldMirror.zFin 𝔭 * step 𝔭) := by gcongr; exact le_of_not_ge (mt (zero _) ne)
  exact ((graph_le f 𝔭 σ).resolve_right (near.trans_lt l).ne).trans (min_le_of_right_le near)

variable (k : IsChains c)
include k

theorem eventually_flat : ∀ᶠ K in atTop, ∀ W, IsWedge K W → (fun p => band (c p) (turn n W)) ∈ flats {p | IsFinite (c p)} := by
  have smooth : ContDiff ℝ (⊤ : ℕ∞) (turn n bump) := by have := bump.contDiff (n := ⊤); unfold turn; fun_prop
  have compact : HasCompactSupport (turn n bump) := (bump.hasCompactSupport.comp_homeomorph (.neg ℝ)).mul_left
  obtain ⟨C, h⟩ := k.exists_bandOrder_translate_eq smooth compact
  obtain ⟨B, bound⟩ := (Late.of_compact (K := 1 / 2) smooth.continuous (fun _ => mul_nonneg (by positivity) bump.nonneg) compact).le
  choose H H' x y s t e using h
  refine (eventually_ge_atTop (|C| + 1)).mono fun K big W ⟨r, M, a, l, sum⟩ => ?_
  have pos (j : ℕ) : 0 ≤ a j * exp (j - r) := mul_nonneg (l j).1 (exp_pos _).le
  have le (j : ℕ) : a j * exp (j - r) * (C * exp (C * |j - r|)) ≤ M * |C| * exp (|C| * |r| - r) * exp (j * -1) := by
    have M0 : 0 ≤ M := by simpa using (l 0).1.trans (l 0).2
    refine (mul_le_mul_of_nonneg_left (show _ ≤ |C| * exp (|C| * (j + |r|)) by
      gcongr ?_ * exp ?_; exacts [le_abs_self C, mul_le_mul (le_abs_self C) (by simpa using abs_sub (j : ℝ) r) (abs_nonneg _) (abs_nonneg _)]) (pos j)).trans ?_
    grw [(l j).2, mul_assoc M, mul_mul_mul_comm, mul_assoc (M * _), ← exp_add, ← exp_add, ← exp_add]
    gcongr _ * exp ?_; nlinarith [j.cast_nonneg (α := ℝ)]
  obtain ⟨⟨u, conv⟩, v, -⟩ := And.intro (convex_tsum (fun j => x (j - r)) (fun _ => s _) pos one_pos le) (convex_tsum (fun j => y (j - r)) (fun _ => t _) pos one_pos le)
  refine ⟨_, _, u, v, fun p f => ?_⟩
  have one (t) : HasSum (fun σ => graph (c p) σ * turn n bump (σ - t)) (H t p) := (summable_graph (k.fixed p) (C := B / exp (t / 2)) fun σ =>
    (abs_of_nonneg (mul_nonneg (by positivity) bump.nonneg)).trans_le ((bound (σ - t)).trans_eq (by rw [mul_sub, exp_sub]; ring_nf))).hasSum_iff.2 (e t p f).1
  have eq : band (c p) (turn n W) = _ := ((hasSum_swap (fun j σ => mul_nonneg (pos j) (mul_nonneg (graph_nonneg ..) (mul_nonneg (by positivity) bump.nonneg)))
    (fun j : ℕ => (one (j - r)).mul_left (a j * exp (j - r))) (conv p)).2.congr_fun fun σ =>
      ((((sum (-σ)).mul_left (fdeg n * exp σ)).mul_left (graph (c p) σ)).congr_fun fun j => by
        simp only [turn, neg_sub, neg_add_eq_sub, exp_sub σ]; field_simp).tsum_eq.symm).tsum_eq
  exact ⟨eq, eq.trans (by simp only [(e _ p f).1.symm.trans (e _ p f).2, mul_neg, tsum_neg])⟩

theorem eventually_above : ∀ᶠ K in atTop, ∀ W, Late K W →
    ∃ N, IsConvex N ∧ (∀ p, IsFinite (c p) → band (c p) (turn n W) ≤ N p) ∧ ∀ p, (c p).z = 0 → ¬IsFinite (c p) → N p ≤ 0 := by
  obtain ⟨d, D, bound⟩ := k.bound
  obtain ⟨E, E0, gauge : ∀ t O, _ ≤ _⟩ := GraphBandOrders.IsPair.gauge_le (F := seedMap n) (G := seedMap n) (by simpa using GraphBandOrders.isPair_seed) (by simp) (by simp) d
  have size (t) : SizeLE (fun p => (c p).val (thetaUnit n t)) (|D| * (E * exp (2 * d * |t|))) := fun p => (bound _ p).trans <| by
    have := majorant_pos p
    have := Test.gauge_nonneg (thetaUnit n t).val d
    gcongr; exacts [le_abs_self _, gauge t _]
  have neg (p z no) := Link.thetaUnit_nonpos (k.fixed p) z no
  have ℓ0 : 0 < n * log 2 := by have := NeZero.pos n; positivity
  generalize n * log 2 = ℓ at neg ℓ0
  refine (eventually_ge_atTop (2 * d + 2 : ℝ)).mono fun K big W h => ?_
  obtain ⟨⟨s, zero⟩, M, le⟩ := And.intro (eventually_atTop.1 h.zero) h.le
  have Φ := GraphBandOrders.profile_pos (GraphBandOrders.le_two n)
  obtain ⟨A, top⟩ := (isCompact_Icc (a := -|s|) (b := ℓ)).exists_bound_of_continuousOn (f := fun x => fdeg n * M * exp ((1 - K) * x) / GraphBandOrders.profile n x)
    (Continuous.div (by fun_prop) (GraphBandOrders.decays_profile n 0).choose_spec.continuous (Φ · |>.ne')).continuousOn
  obtain ⟨convex, conv⟩ := convex_tsum (a := fun j => |A| * exp ((1 - K) * (j * ℓ))) (A := |A| * (|D| * E)) (fun j => Divisors.unit_mem (k.unit (thetaUnit n (j * ℓ))))
    (fun j => size (j * ℓ)) (fun _ => by positivity) ℓ0 fun j => by
      have : 0 ≤ j * ℓ := by positivity
      rw [← mul_assoc |D|, mul_mul_mul_comm, ← exp_add, abs_of_nonneg this]; gcongr; nlinarith
  refine ⟨_, convex, fun p f => ?_, fun p z no => tsum_nonpos fun j => mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg p z no j)⟩
  have pos (j : ℕ) (σ) : 0 ≤ |A| * exp ((1 - K) * (j * ℓ)) * (graph (c p) σ * GraphBandOrders.profile n (σ - j * ℓ)) := mul_nonneg (by positivity) (mul_nonneg (graph_nonneg ..) (Φ _).le)
  obtain ⟨each, sum⟩ := hasSum_swap pos (fun j => (hasSum_thetaUnit (k.fixed p) f _).mul_left _) (conv p)
  refine le_of_abs_le (tsum_of_norm_bounded (E := ℝ) sum fun σ => ?_)
  obtain late | early := le_total s (-σ)
  · simpa [turn, zero _ late] using tsum_nonneg (pos · σ)
  have g := graph_nonneg (c p) σ
  obtain ⟨j, m⟩ : ∃ j : ℕ, σ - j * ℓ ∈ Set.Icc (-|s|) ℓ := (le_total σ 0).elim (fun l => ⟨0, by constructor <;> simp <;> linarith [le_abs_self s]⟩) fun l =>
    ⟨⌊σ / ℓ⌋₊, by linarith [(le_div_iff₀ ℓ0).1 (Nat.floor_le (div_nonneg l ℓ0.le)), abs_nonneg s], by linarith [(div_lt_iff₀ ℓ0).1 (Nat.lt_floor_add_one (σ / ℓ))]⟩
  refine le_trans ?_ ((each σ).le_tsum j fun i _ => pos i σ)
  grw [turn, norm_of_nonneg (mul_nonneg g (mul_nonneg (by positivity) (h.2 _))), le, mul_left_comm _ (graph ..), mul_right_comm |A|,
    ← (div_le_iff₀ (Φ _)).1 ((le_of_abs_le (top _ m)).trans (le_abs_self A)), mul_mul_mul_comm, mul_assoc (_ * M), ← exp_add, ← exp_add]
  ring_nf; rfl

end FormsAsCovers.Cover.GraphMeasures

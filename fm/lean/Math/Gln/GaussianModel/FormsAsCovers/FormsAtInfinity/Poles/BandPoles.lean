import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.UnitPole
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.FlatAtFinitePlaces

noncomputable section

namespace FormsAsCovers.Infinity.Pole
open Grand Grand.Limit Real Set NumberField FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders
open scoped ContDiff SchwartzMap

variable {n l : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)] {P : Type} [Divisors P] {ψ : ℝ → ℝ}
attribute [local instance] HasField.neZero
local notation "V" => Euc (Fin n)

structure IsOrder (c : Chain n) (ψ : ℝ → ℝ) (M W : ℝ) : Prop where
  finite : IsFinite c → HasSum (fun σ => graph c σ * ψ σ) W
  pole : IsQuaternion c → |W - depth c * ψ (spot c)| ≤ M * (c.z + c.mirror.z)

namespace IsOrder
omit [RankOne n] [IsGauss (Fld n)]
variable {c : Chain n} {χ : ℝ → ℝ} {M N W X : ℝ}

theorem mono (h : IsOrder c ψ M W) (le : M ≤ N) : IsOrder c ψ N W :=
  ⟨h.1, fun q => (h.2 q).trans (mul_le_mul_of_nonneg_right le (add_nonneg c.z_nonneg c.mirror.z_nonneg))⟩

theorem zero : IsOrder c (fun _ => 0) 0 0 := ⟨by simp, by simp⟩

theorem add (h : IsOrder c ψ M W) (k : IsOrder c χ N X) : IsOrder c (fun σ => ψ σ + χ σ) (M + N) (W + X) :=
  ⟨fun z => by simpa only [mul_add] using (h.1 z).add (k.1 z), fun q => by grw [mul_add, add_sub_add_comm, abs_add_le, h.2 q, k.2 q, add_mul]⟩

theorem mul (h : IsOrder c ψ M W) (a : ℝ) : IsOrder c (fun σ => a * ψ σ) (|a| * M) (a * W) :=
  ⟨fun z => by simpa only [mul_left_comm] using (h.1 z).mul_left a, fun q => by grw [mul_left_comm, ← mul_sub, abs_mul, h.2 q, mul_assoc]⟩

end IsOrder

structure HasShape (T : Chain n → V ≃ₗᵢ[ℝ] V) (l : ℕ) (M : ℝ) (φ : Exponent n) (θ : ℝ → (V ≃ₗᵢ[ℝ] V) → ℝ) : Prop where
  sized : GraphBandOrders.Sized l M φ
  order {c : Chain n} : c.IsFixed → IsOrder c (fun σ => θ σ (if c.z = 0 then angle (square c) σ else T c)) M (c.val φ)

theorem HasShape.sum {T} {I : Type} (s : Finset I) {M w : I → ℝ} {φ : I → Exponent n} {θ : I → _} (h : ∀ i, HasShape T l (M i) (φ i) (θ i)) {B}
    (le : ∑ i ∈ s, |w i| * M i ≤ B) : HasShape T l B (∑ i ∈ s, w i • φ i) fun σ O => ∑ i ∈ s, w i * θ i σ O := by
  refine ⟨.sum s (h · |>.sized) le, fun {c} f => .mono ?_ le⟩
  rw [show c.val (∑ i ∈ s, w i • φ i) = ∑ i ∈ s, w i * c.val (φ i) by simp]
  clear le
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons i _ _ ih => simpa only [Finset.sum_cons] using (((h i).order f).mul (w i)).add ih

variable (two : n = 2)
include two

theorem exists_shapes : ∃ T, ∀ {F G : 𝓢(V, ℝ)} (p : GraphBandOrders.IsPair F G) (a b), ∀ l ≥ 8, ∃ C ≥ 0, ∀ t O,
    HasShape T l (C * exp (2 * l * |t|)) (p.exponent a b t O) fun σ O' => theta F (σ - t) (O'.trans O.symm) := by
  obtain ⟨C, pC, pole⟩ := exists_pole two
  choose! T pole using pole
  refine ⟨T, fun {F G} p a b l le => ?_⟩
  have pS := Schwartz.size_nonneg l F
  refine ⟨(1 + C) * Schwartz.size l F, by positivity, fun t O => ?_⟩
  have size : (Test.cell (moved F t O) 0 1).seminorm l ≤ exp (2 * l * |t|) * Schwartz.size l F := by simpa [Test.gauge] using gauge_moved (F := F) t O l
  have pos : 0 ≤ exp (2 * l * |t|) * Schwartz.size l F := by positivity
  refine ⟨by simpa [GraphBandOrders.Sized, IsPair.exponent] using size.trans (by linarith [mul_nonneg pC pos]), fun {c} f =>
    ⟨fun z => by simpa only [z.1, ite_true] using p.hasSum_val a b t O f z, fun q => ?_⟩⟩
  rw [ite_eq_right q.2.choose_spec.z_pos.ne', ← theta_moved]
  refine (pole c q (moved F t O) (by simpa) ((p.moved t O).integral_eq.trans (by simpa))).trans
    (mul_le_mul_of_nonneg_right ?_ (add_nonneg c.z_nonneg c.mirror.z_nonneg))
  have slice := Test.seminorm_le_iff.1 (le_refl ((Test.cell (moved F t O) 0 1).seminorm l)) 0
  rw [show (Test.cell (moved F t O) 0 1).slice 0 = moved F t O by ext; simp [Test.cell_apply]] at slice
  grw [Schwartz.size_mono _ le, slice, size]; linarith

theorem exists_isOrder_theta : ∃ C ≥ 0, ∀ t (c : Chain n), c.IsFixed → IsOrder c (fun σ => profile n (σ - t)) (C * exp (16 * |t|)) (c.val (thetaUnit n t)) := by
  obtain ⟨T, h⟩ := exists_shapes two
  obtain ⟨C, pC, h⟩ := h (F := seedMap n) (G := seedMap n) (by simpa using isPair_seed) (by simp) (by simp) 8 le_rfl
  refine ⟨C, pC, fun t c f => ?_⟩
  have := (h t (.refl ..)).order f
  simp only [coe_seedMap, theta_seed] at this
  exact this.mono (by norm_num)

theorem exists_local : ∃ T, ∀ l ≥ 8, ∃ C ≥ 0, ∀ M ψ, Decays (2 * l + 1) M ψ → 0 ≤ ψ → ∀ h (O : V ≃ₗᵢ[ℝ] V), ∃ φ θ, HasShape T l (C * M * exp (-|h|)) φ θ ∧
    θ h O = ψ h ∧ (∀ σ O', Nested (σ - h) (O'.trans O.symm) → 1 / 8 ≤ |σ - h| → θ σ O' = 0) ∧ ∀ σ O', θ σ O' ≤ if |σ - h| < 1 / 8 then ψ σ else 0 := by
  refine (exists_shapes two).imp fun T shapes l big => ?_
  let cut : ContDiffBump (0 : ℝ) := ⟨1 / 9, 1 / 8, by simp, by norm_num⟩
  have zero {s : ℝ} (h : 1 / 8 ≤ |s|) : cut s = 0 := cut.zero_of_le_dist (by simpa [cut] using h)
  have N (i : Fin 4) : Narrow fun s => cut s * ![1, s, -s, -s ^ 2] i :=
    ⟨cut.contDiff.mul (by fin_cases i <;> dsimp <;> fun_prop), fun h => by rw [zero h, zero_mul]⟩
  choose f g p a b le using fun i => (N i).exists_minorant two.le
  choose F eF using fun i => (p i).schwartz
  choose G eG using fun i => (p i).symm.schwartz
  simp only [← eF, ← eG] at p a b le
  choose C pos shape using fun i => shapes (p i) (a i) (b i) l big
  refine ⟨∑ i, exp (2 * l + 1) * C i, Finset.sum_nonneg fun i _ => mul_nonneg (exp_pos _).le (pos i), fun M ψ d nn h O => ?_⟩
  obtain ⟨a, bound, taylor⟩ := d.taylor h
  set B := M * exp (↑(2 * l + 1) - ↑(2 * l + 1) * |h|) with e
  let w := ![ψ h, max a 0, max (-a) 0, B]
  have W (i) : 0 ≤ w i ∧ |w i| ≤ B := by have : 0 ≤ ψ h := nn h; clear_value B; clear * - this bound; fin_cases i <;> dsimp [w] <;> grind only [= abs.eq_1, = max_def]
  refine ⟨_, _, .sum .univ (w := w) (shape · h O) ?_, ?_, fun σ O' m far => ?_, fun σ O' => ?_⟩
  · rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ => ?_
    have := pos i
    grw [(W i).2, e, mul_mul_mul_comm, ← exp_add, mul_assoc (exp _), mul_rotate (exp _), mul_assoc (C i * M), ← exp_add]
    push_cast; ring_nf; rfl
  · have m : Nested (h - h) (O.trans O.symm) := .inl fun v => by simp [node]
    simp only [fun i => (le i _ _).2 m]
    simp [Fin.sum_univ_four, w, cut.eventuallyEq_one.self_of_nhds]
  · simp only [fun i => (le i _ _).2 m, zero far]; simp
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i ..).1 (W i).1).trans ?_
  simp only [mul_left_comm (w _), ← Finset.mul_sum]
  split_ifs with m
  · refine (mul_le_mul_of_nonneg_left ?_ cut.nonneg).trans (mul_le_of_le_one_left (nn σ) cut.le_one)
    have := taylor (σ - h) (by linarith)
    rw [add_sub_cancel, ← max_zero_sub_eq_self a] at this
    rw [Fin.sum_univ_four]; dsimp [w]; linarith
  · rw [zero (not_lt.1 m), zero_mul]

variable {c : P → Chain n} (k : IsChains c)
include k

theorem exists_convex : ∃ K C, ∀ M > 0, ∀ ψ, Decays K M ψ → 0 ≤ ψ → ∃ H, IsConvex H ∧ SizeLE H (C * M) ∧ H.FactorsThrough c ∧
    ∀ p, IsOrder (c p) ψ (C * M) (H p) := by
  obtain ⟨l, C, sup⟩ := k.exists_sup
  obtain ⟨T, loc⟩ := exists_local two
  obtain ⟨A, A0, loc⟩ := loc (l + 8) (by simp)
  obtain ⟨B, B0, sum⟩ := exists_sum_le n
  obtain ⟨D, D0, act⟩ := Test.gauge_act_le (E := ℝ) (squareFrame n) (l + 8)
  refine ⟨2 * (l + 8) + 1, max (C * (D * (A * (B + 1) + 1))) (A * (B + 1)), fun M M0 ψ d nn => ?_⟩
  have empty := HasShape.sum (T := T) (l := l + 8) (I := Empty) (M := 0) (w := 0) (φ := 0) (θ := 0) (B := A * M * (B + 1)) ∅ nofun (by simp; positivity)
  obtain ⟨H, convex, size, lub⟩ := sup (D * (A * (B + 1) + 1) * M) (by positivity) {φ | ∃ θ, HasShape T (l + 8) (A * M * (B + 1)) φ θ ∧ ∀ σ O, θ σ O ≤ ψ σ}
    ⟨_, empty, fun σ _ => nn σ⟩ fun φ ⟨_, ⟨⟨a, b⟩, _⟩, _⟩ => by
      have := act ((squareFrame n)⁻¹ • φ.val)
      rw [smul_inv_smul] at this
      refine (φ.val.gauge_mono (l.le_add_right 8)).trans (this.trans ?_)
      grw [Test.gauge, Nat.dvd_one.1 a, b]; simp; linarith [mul_pos D0 M0]
  choose φ θ shape eq far le using loc M ψ d nn
  refine ⟨H, convex, size.mono (by grw [← le_max_left, mul_assoc C]), fun p q e => (lub p).unique (e ▸ lub q),
    fun p => .mono (M := A * M * (B + 1)) ⟨fun z => ?_, fun q => ?_⟩
    (by grw [← le_max_right, mul_right_comm])⟩
  swap
  · have pole {M φ θ} (h : HasShape T (l + 8) M φ θ) := abs_le.1 (show |(c p).val φ - depth (c p) * θ (spot (c p)) (T (c p))| ≤ M * ((c p).z + (c p).mirror.z) by
      simpa only [q.2.choose_spec.z_pos.ne', ite_false] using (h.order q.1).2 q)
    have one := HasShape.sum (I := Unit) (w := 1) (B := A * M * (B + 1)) .univ (fun _ => shape (spot (c p)) (T (c p))) (by
      simp only [Finset.univ_unique, Pi.one_apply, abs_one, one_mul, Finset.sum_singleton]; gcongr; exact le_add_of_nonneg_of_le B0 (by simp))
    simp only [Finset.univ_unique, Pi.one_apply, one_smul, one_mul, Finset.sum_singleton] at one
    have lower := (lub p).1 ⟨_, ⟨_, one, fun σ O => (le ..).trans (by split_ifs; exacts [le_rfl, nn σ])⟩, rfl⟩
    refine abs_le.2 ⟨by linarith [eq .. ▸ (pole one).1], sub_le_iff_le_add.2 ((lub p).2 (forall_mem_image.2 fun φ ⟨θ, s, le⟩ => ?_))⟩
    linarith [(pole s).2, mul_le_mul_of_nonneg_left (le (spot (c p)) (T (c p))) (depth_nonneg (c p))]
  have f := k.fixed p
  have series {M φ θ} (h : HasShape T (l + 8) M φ θ) : HasSum (fun σ => graph (c p) σ * θ σ (angle (square (c p)) σ)) ((c p).val φ) := by
    simpa only [z.1, ite_true] using (h.order f).1 z
  have S : HasSum _ (band (c p) ψ) := (summable_graph f (C := M) fun σ => (d.abs_le σ).trans (by
    gcongr; push_cast; nlinarith [abs_nonneg σ, neg_abs_le σ, l.cast_nonneg (α := ℝ)])).hasSum
  convert S
  refine le_antisymm ((lub p).2 (forall_mem_image.2 fun φ ⟨θ, s, le⟩ => hasSum_le (fun _ => mul_le_mul_of_nonneg_left (le ..) (graph_nonneg ..)) (series s) S))
    (hasSum_le_of_sum_le ((hasSum_subtype_iff_of_support_subset (s := {σ | graph (c p) σ ≠ 0}) (Function.support_mul_subset_left ..)).2 S) fun s => ?_)
  refine (lub p).1 ⟨_, ⟨_, .sum s (w := 1) (fun h => shape h (angle (square (c p)) h)) ?_, fun σ O => ?_⟩, ?_⟩ <;> simp only [Pi.one_apply, abs_one, one_mul, one_smul]
  · rw [← Finset.mul_sum]; gcongr; exact (sum _ f s).trans (by simp)
  · refine (Finset.sum_le_sum fun h _ => le ..).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (nn σ) (mod_cast Finset.card_le_one.2 fun a i b j => Subtype.ext (graph_apart f a.2 b.2 (by
      linarith [(Finset.mem_filter.1 i).2, (Finset.mem_filter.1 j).2, abs_sub_le a.1 σ b, abs_sub_comm σ a])))
  rw [map_sum]
  refine Finset.sum_congr rfl fun h _ => ((series (shape ..)).unique (hasSum_single h.1 fun σ ne => mul_eq_zero.2 (or_iff_not_imp_left.2 fun o => ?_))).trans (by rw [eq]; rfl)
  exact far _ _ _ _ (nested f o h.2) (le_of_not_gt fun l => ne (graph_apart f o h.2 (by linarith)))

theorem exists_convex_equation_isOrder (d : ContDiff ℝ ∞ ψ) (s : HasCompactSupport ψ) : ∀ᶠ C in Filter.atTop, ∀ t, ∃ H : P → ℝ,
    IsConvex H ∧ SizeLE H (C * exp (C * |t|)) ∧ H.FactorsThrough c ∧ ∀ p, IsOrder (c p) (fun σ => ψ (σ - t)) (C * exp (C * |t|)) (H p) := by
  obtain ⟨K, C, convex⟩ := exists_convex two k
  obtain ⟨A, A0, le⟩ := exists_le_profile two.le d.continuous s
  obtain ⟨M, M0, dec⟩ : ∃ M > 0, Decays K M fun σ => ψ σ + A * profile n σ :=
    have h@⟨a, b, k⟩ := (exists_decays d s K).choose_spec.add ((decays_profile n K).choose_spec.mul A)
    ⟨_, add_pos_of_nonneg_of_pos (Decays.nonneg h) one_pos, a, b, fun σ => ⟨(k σ).1, (k σ).2.1, (k σ).2.2.trans (by gcongr ?_ * _; simp)⟩⟩
  obtain ⟨j, D, bound⟩ := k.bound
  obtain ⟨E, E0, gauge : ∀ t O, _ ≤ _⟩ := IsPair.gauge_le (F := seedMap n) (G := seedMap n) (by simpa using isPair_seed) (by simp) (by simp) j
  obtain ⟨L, L0, order⟩ := exists_isOrder_theta two
  filter_upwards [Filter.eventually_ge_atTop (K : ℝ), Filter.eventually_ge_atTop (2 * j : ℝ), Filter.eventually_ge_atTop (|C| * M + A * |D| * E),
    Filter.eventually_ge_atTop 16, Filter.eventually_ge_atTop (|C| * M + A * L)] with B a b e b' e' t
  obtain ⟨H, con, size, same, sum⟩ := convex _ (by positivity) _ (dec.translate t) fun σ => by have := (abs_le.1 (le (σ - t))).1; dsimp; linarith
  have unit : SizeLE (fun p => (c p).G (thetaUnit n t)) (|D| * (E * exp (B * |t|))) := fun p => (bound _ p).trans (by
    have := Divisors.majorant_pos p
    have := Test.gauge_nonneg (thetaUnit n t).val j
    gcongr; exacts [le_abs_self _, (gauge t _).trans (by gcongr)])
  refine ⟨_, con.sub_unit (Submodule.smul_mem _ A (k.unit (thetaUnit n t))), (size.sub (unit.const_mul A0)).mono ?_,
    fun p q e => by simp [same e, e], fun p => ?_⟩
  · grw [le_abs_self C, a]; linarith [mul_le_mul_of_nonneg_right e (exp_nonneg (B * |t|))]
  have := ((sum p).add ((order t _ (k.fixed p)).mul (-A))).mono (N := B * exp (B * |t|)) (by
    grw [le_abs_self C, a, b', abs_neg, abs_of_nonneg A0]; linarith [mul_le_mul_of_nonneg_right e' (exp_nonneg (B * |t|))])
  simpa [← sub_eq_add_neg] using this

end FormsAsCovers.Infinity.Pole

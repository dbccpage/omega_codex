import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.HalfBall.ThetaUnitSeries
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.HalfBall.TwoUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.HalfBall.BumpOrder

noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open Grand NumberField Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch FormsAsCovers.Infinity.Pole Set Real
open FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders Grand.𝔸

theorem abs_le_exp {ψ : ℝ → ℝ} (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (ψ0 : 0 ≤ ψ) (one : ψ ≤ 1) (σ) : |ψ σ| ≤ exp 1 * exp (-|σ|) := by
  rw [abs_of_nonneg (ψ0 σ), ← exp_add]
  exact (eq_or_ne (ψ σ) 0).elim (·.trans_le (exp_pos _).le) fun ne => (one σ).trans (one_le_exp (by linarith [near σ ne]))

variable {P : Type} {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {K : Complexify (base n) 1} {c : P → Chain (base n)} {V : P → ℝ} {ψ : ℝ → ℝ}
  {M : ℝ} {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rot : K.rot = acting (base n) i)
include hi two rot

set_option maxHeartbeats 600000 in
theorem IsRound.exists_lens {l} {B : TrueBall K c V l} (round : IsRound ψ B) (h : IsPolar K c V ψ M) (ψ0 : 0 ≤ ψ) {v}
    (good : ∀ p, 0 < (c p).zFin v → (c p).IsFixed ∧ (c p).zp 2 = 0 ∧ (0 < V p ∨ 0 < (c p).fieldMirror.zFin v → HasSum (fun σ => graph (c p) σ * ψ σ) (8 * V p))) :
    ∃ L : B.Lens (c · |>.zFin v) (c · |>.fieldMirror.zFin v), L.units = (fun g p => (c p).G g) '' {g | ∃ f, IsUnitOf K f g} ∧
      ∃ a > 0, ∀ p, ¬0 < B.wide p → B.Region (c · |>.zFin v) (c · |>.fieldMirror.zFin v) p → ‖L.b p - L.γ‖ ≤ L.r → a ≤ ψ (log ((c p).fieldMirror.zFin v / (c p).zFin v)) := by
  classical
  obtain ⟨γ, size, centre, inside, wide, -, steps⟩ := round
  have γ0 : 0 < ‖γ‖ := by linarith [size.1]
  obtain ⟨r, r0, disc⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (((h.smooth.continuous.continuousAt.comp
    (by fun_prop (disch := positivity) : ContinuousAt (fun b : ℂ => -log (‖b‖ ^ 2)) γ)).eventually_const_le (half_lt_self inside)))
  obtain ⟨b, place, value⟩ := exists_value hi two rot size v
  obtain ⟨A, single, A0⟩ := ((Wild.eventually_single (n := base n) (exp_pos 1).le).and (eventually_ge_atTop 0)).exists
  have s0 := step_pos (v := v); have M0 := h.nonneg
  replace single {p} (z : 0 < (c p).zFin v) (z') := abs_le.1 (single (good p z).1 z z' ((good p z).2.2 (.inr z')) (abs_le_exp h.near ψ0 h.one))
  have z0 p := (c p).z_nonneg; have e0 p : 0 ≤ (c p).zFin v := Chain.zFin_nonneg ..
  choose! x lab ratio near using wide
  have long {p} (m : 0 < B.wide p) : 22 / 25 ≤ ‖(x p).1 0 0‖ := let ⟨u, e, l⟩ := (near p m).2; by
    have := (abs_le.1 ((abs_norm_sub_norm_le ..).trans l)).1; rw [norm_mul, e] at this; linarith [size.1]
  choose! a far short sum using fun p (m : 0 < B.wide p) => exists_node (.mk' (fun t : Atom 1 => (x p).1 0 0 * t 0) (by simp [mul_add])) (s := ‖(x p).1 0 0‖ ^ 2)
    (by grw [← long m]; norm_num) size fun t ne => ⟨(t 0).norm, GaussianInt.norm_pos.2 fun e => ne (by simpa [funext_iff]), by simp [mul_pow, Complex.normSq_eq_norm_sq]⟩
  let D p : NNReal := ⟨if 0 < B.wide p then depth (c p) else graph (c p) (log ((c p).fieldMirror.zFin v / (c p).zFin v)), ite_nonneg (depth_nonneg _) (Graph.graph_nonneg ..)⟩
  have eD p : (D p : ℝ) = ite .. := rfl
  have order {f g} (unit : IsUnitOf K f g) (on : IsLocal γ (1 / 100) f) : ∃ C, ∀ p, B.Region (c · |>.zFin v) (c · |>.fieldMirror.zFin v) p →
      |(c p).G g - D p * f (if 0 < B.wide p then a p else b (c p))| ≤ C * ((c p).z + (c p).zFin v) := by
    obtain ⟨⟨C, first⟩, E, second⟩ := And.intro unit.pole (value unit on)
    refine ⟨max (3 * |C|) E, fun p m => ?_⟩
    have := z0 p; have := e0 p; have := (c p).mirror.z_nonneg
    rw [eD]; split_ifs with w
    · grw [← (sum p w unit.null on).tsum_eq, ← e0 p, ← le_max_left]
      exact (first (lab p w)).trans (by grw [le_abs_self C, show (c p).mirror.z ≤ 2 * (c p).z by linarith [ratio p w]]; simp; linarith)
    have m := m.resolve_left w
    grw [second _ (good p (by linarith [m.1, m.2])).1 m.1 m.2, ← z0 p, zero_add, ← le_max_right]
  refine ⟨⟨γ, min r (1 / 100), D, fun p => if 0 < B.wide p then a p else b (c p), _, image_subset_range _ {g | ∃ f, IsUnitOf K f g}, by positivity, ⟨z0, e0⟩, fun _ => sharp_of_pos,
    fun f smooth on => ?_, ?_, fun ε ε0 => ?_, fun δ δ0 => ?_, A * step v, fun p z deep => ?_⟩, rfl, _, half_pos inside, fun p w m l => by
      obtain ⟨z', le⟩ := m.resolve_left w
      simp only [ite_eq_right w, le_min_iff] at l
      have := disc (mem_closedBall_iff_norm.2 l.1)
      rwa [Function.comp_apply, (place _).2 l.2, max_eq_right ((le_div_iff₀ z').2 (by linarith)), ← log_inv (_ / _), inv_div] at this⟩
  · replace on x ne := (on x ne).trans (min_le_right ..)
    obtain ⟨F, g, unit, eq⟩ := exists_unitOf K ⟨smooth, .of_support_subset_isCompact (isCompact_closedBall γ _) fun x ne => mem_closedBall_iff_norm.2 (on x ne)⟩
      (by_contra fun ne => by have := on 0 ne; rw [zero_sub, norm_neg] at this; linarith [size.1])
    exact ⟨_, ⟨g, ⟨F, unit⟩, rfl⟩, (order unit fun b l ne => on b (eq b l ▸ ne)).imp fun C k p m => by rw [← eq _ (by split <;> [exact far p ‹_›; exact (place _).1])]; exact k p m⟩
  · obtain ⟨C, l₁, l₂, l₃⟩ := ((eventually_ge_atTop M).and ((eventually_ge_atTop (A * step v)).and (eventually_ge_atTop (16 / ψ (-log (‖γ‖ ^ 2)))))).exists
    have C0 := M0.trans l₁
    refine ⟨C, C0, fun p m => ?_⟩
    obtain ⟨σ, le, eq⟩ : ∃ σ, D p * ψ σ ≤ 8 * (V p + C * ((c p).z + (c p).zFin v)) ∧
        ∀ u, u = (if 0 < B.wide p then a p else b (c p)) → ‖u - γ‖ ≤ 1 / 100 → σ = -log (‖u‖ ^ 2) := by
      have i := mul_nonneg C0 (z0 p); have j := mul_nonneg C0 (e0 p)
      rw [eD]; split_ifs with w
      · have k := lab p w
        exact ⟨spot (c p), by linarith [(h.labels k.pos.1 k.pos.2.1).choose_spec.2.2, mul_le_mul_of_nonneg_left (ratio p w) M0, mul_le_mul_of_nonneg_right l₁ (z0 p)],
          by rintro _ rfl l; rw [(short p w l).1, (k.order ((near p w).1.trans (by linarith [long w]))).2]⟩
      obtain ⟨z', le⟩ := m.resolve_left w
      exact ⟨log ((c p).fieldMirror.zFin v / (c p).zFin v), by linarith [(single (by linarith) z').1, mul_le_mul_of_nonneg_right l₂ (e0 p)],
        by rintro _ rfl l; rw [(place _).2 l, max_eq_right ((le_div_iff₀ z').2 (by linarith)), ← log_inv, inv_div]⟩
    have V0 : 0 ≤ V p + C * ((c p).z + (c p).zFin v) := by linarith [mul_nonneg (D p).coe_nonneg (ψ0 σ)]
    refine ⟨by linarith, fun l => ?_⟩
    have := mul_le_mul_of_nonneg_left (disc (mem_closedBall_iff_norm.2 (le_min_iff.1 l).1)) (D p).coe_nonneg
    rw [eq _ rfl (le_min_iff.1 l).2] at le
    grw [← l₃, div_mul_eq_mul_div, le_div_iff₀ inside]; dsimp only [Function.comp] at this; linarith
  · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (lt_min ε0 (by simp : (0 : ℝ) < 1 / 100))] with k small
    obtain ⟨_, _, δ, le, u, eq, step⟩ := steps k
    obtain ⟨f, g, unit, on, t, t0, dot⟩ := step.dot
    replace on b l ne := le_min_iff.1 ((on b l ne).trans (le.trans small))
    obtain ⟨⟨C, near⟩, E, bounded⟩ := And.intro (order unit fun b l ne => (on b l ne).2) (unit.bump.1.continuous.bounded_above_of_compact_support unit.bump.2)
    refine ⟨t * max C E, fun p m => ?_⟩
    have := z0 p; have := e0 p
    grw [eq, Function.comp_apply, dot, show (c p).anomaly 2 ≤ 0 from max_eq_right_iff.1 (m.elim (fun w => (c p).zp_eq_zero_of_z_pos (lab p w).pos.1 2) fun m => (good p (by linarith [m.1, m.2])).2.1),
      mul_zero, add_zero, sub_le_iff_le_add'.1 (le_of_abs_le (near p m)), mul_assoc, mul_add (max C E)]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (by grw [← le_max_left])) t0
    have big : 1 / 2 ≤ ‖if 0 < B.wide p then a p else b (c p)‖ := by split <;> [exact far p ‹_›; exact (place _).1]
    generalize (if 0 < B.wide p then a p else b (c p)) = y at big ⊢
    split; exacts [by grw [← le_max_right, ← bounded y, ← le_norm_self, mul_comm], by simp [not_imp_comm.1 (on y big · |>.1) ‹_›]]
  · obtain ⟨ε, ε0, close⟩ := Metric.continuousAt_iff.1 (show ContinuousAt slant (γ, 0) by unfold slant; fun_prop (disch := positivity)) δ δ0
    refine ⟨min (ε / 2) (1 / 100), by positivity, log (2 / ε), fun p w le deep => ?_⟩
    simp only [eD, ite_eq_left w, le_min_iff] at le deep
    obtain ⟨e, t, (eq : (x p).1 0 0 * t 0 = a p)⟩ := short p w le.2
    have k := lab p w; have x0 : 0 < ‖(x p).1 0 0‖ := by linarith [long w]
    replace e := (sq_eq_sq₀ (norm_nonneg _) x0.le).1 e
    have one := unit_pow (u := t 0) (mul_left_cancel₀ x0.ne' (by rw [← norm_mul, eq, e, mul_one]))
    rw [k.graph, centre, show slant ((x p).1 0 0, height (x p)) = slant (a p, height (x p)) by simp only [slant, e]; rw [← eq, mul_pow, one, mul_one], ← dist_eq_norm]
    refine (close (max_lt (by rw [dist_eq_norm]; linarith) ?_)).le
    rw [(k.order ((near p w).1.trans (by linarith [long w]))).1, mul_comm, mul_lt_mul_iff_right₀ k.pos.1] at deep
    have := k.pos.2.2
    rw [dist_zero_right, norm_of_nonneg this.le]
    exact not_le.1 fun l => deep.not_ge (by gcongr; linarith [norm_sub_norm_le (a p) γ, size.2])
  have V0 : 0 < V p := lt_of_le_of_lt (by positivity) deep
  have z' : 0 < (c p).fieldMirror.zFin v := (Chain.zFin_nonneg ..).lt_of_ne' fun e => by
    have zero σ : graph (c p) σ = 0 := by_contra fun ne => (mul_pos z s0).ne (by
      simpa only [e, zero_mul, mul_zero] using (graph_mass (good p z).1 ne v).2 (min_lt_of_right_lt (by simpa [e] using (Graph.graph_nonneg ..).lt_of_ne' ne)))
    linarith [((good p z).2.2 (.inl V0)).unique (by simpa only [zero, zero_mul] using hasSum_zero : HasSum _ (0 : ℝ))]
  have := (one_sub_inv_le_log_of_pos (div_pos z' z)).trans (le_of_abs_le (h.near _ fun e => by have := (single z z').2; rw [e] at this; linarith))
  exact ⟨z', by field_simp at this; linarith⟩

theorem IsRound.capped {l} {B : TrueBall K c V l} (round : IsRound ψ B) (j) : IsCapped c (B.y j) := fun ρ k => by
  obtain ⟨_, _, _, -, u, eq, step⟩ := round.choose_spec.2.2.2.2.2 j
  obtain ⟨f, g, unit, -, t, t0, dot⟩ := step.dot
  obtain ⟨F, G, pair, F0, G0, -, even⟩ := (exists_even hi two rot).choose_spec unit
  have e : base n = 2 := by simp [base, two]
  have low p : -((log 2)⁻¹ * (c p).anomaly 2) ≤ (c p).z := by rw [Chain.z, div_eq_inv_mul, ← mul_neg]; gcongr; exact le_max_left ..
  refine capped_of_le (add_mem (nsmul_mem (capped_pair e k pair F0 G0) ⌈t⌉₊) (capped_unit (u := fun p => (log 2)⁻¹ * (c (ρ p)).anomaly 2) (Submodule.smul_mem _ (log 2)⁻¹ (k.unit _)) 1
    fun p _ => by dsimp; linarith [low (ρ p), (c (ρ p)).mirror.z_nonneg])) fun p z => ?_
  simp only [Pi.abs_apply, eq, Function.comp, dot, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul _ (_ : ℝ), even]
  grw [abs_add_le, abs_mul t, abs_of_nonneg t0, abs_of_nonneg (neg_nonpos.1 ((low (ρ p)).trans z.1.le)), ← Nat.le_ceil t, abs_mul 2, abs_two]
  linarith [mul_nonneg t0 (abs_nonneg ((c (ρ p)).G g))]

omit hi two rot in
theorem eventually_theta {ψ θ : ℝ → ℝ} (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (one : ψ ≤ 1) (cont : Continuous θ) (pos : ∀ σ, 0 < θ σ) {a A : ℝ} (a0 : 0 < a) :
    ∀ᶠ C : ℝ in atTop, ∀ ⦃σ D φ τ V : ℝ⦄, a ≤ ψ σ → 0 ≤ D → 0 ≤ φ → |τ - D * θ σ| ≤ A * φ → |8 * V - D * ψ σ| ≤ A * φ → τ ≤ C * (V + C * φ) ∧ V ≤ C * (τ + C * φ) := by
  have compact := isCompact_Icc (a := -(1 / 5 : ℝ)) (b := 1 / 5)
  obtain ⟨⟨b, b0, low⟩, B, high⟩ := And.intro (compact.exists_forall_le' cont.continuousOn fun σ _ => pos σ) (compact.exists_bound_of_continuousOn cont.continuousOn)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * A), eventually_ge_atTop (8 * B / a), eventually_ge_atTop (1 / b)] with C C1 large x y σ D φ τ V on D0 φ0 first second
  have m := abs_le.1 (near σ (a0.trans_le on).ne'); have C0 := zero_le_one.trans C1; have ψ1 : ψ σ ≤ 1 := one σ
  rw [div_le_iff₀ ‹_›] at x y
  have e0 := (abs_nonneg _).trans first; have more := le_mul_of_one_le_left e0 C1
  replace large := mul_le_mul_of_nonneg_right large φ0
  rw [abs_le] at first second
  exact ⟨by linear_combination first.2 + D * le_of_abs_le (high σ m) + D / 8 * x + C * D / 8 * on + C / 8 * second.1 + more + C * large + 7 / 8 * C * e0,
    by linear_combination second.2 / 8 + D / 8 * ψ1 + 7 / 8 * (D0 + e0) + D * y + C * D * low σ m + C * first.1 + more + C * large⟩

variable (c) in
structure Ball.Lens.IsTrue {z e e' : P → ℝ} {g 𝒰 w l} {B : Ball z V g 𝒰 w l} (L : B.Lens e e') : Prop where
  capped : ∀ u ∈ L.units ∪ range B.y, IsCapped c u
  ratio ⦃p : P⦄ : 0 < B.wide p → IsQuaternion (c p) ∧ (c p).mirror.z ≤ 2 * z p
  theta : ∀ᶠ C : ℝ in atTop, ∀ p, 0 < B.wide p ∨ B.Region e e' p ∧ ‖L.b p - L.γ‖ ≤ L.r →
    letI τ := (c p).val (thetaUnit _ 0); τ ≤ C * (V p + C * (z p + e p)) ∧ V p ≤ C * (τ + C * (z p + e p))

theorem exists_lenses [Grand.Limit.Divisors P] {N o ε} {pr : P → Pair n} {A : Exact.TubeFamily N pr ε} (band : A.IsBand o ψ V) (smooth : ContDiff ℝ 1 ψ) (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5)
    (ψ0 : 0 ≤ ψ) (one : ψ ≤ 1) {v} (good : ∀ p, 0 < (pr p).det.zFin v → ∀ m ∈ [2, N, A.d], (pr p).det.zp m = 0) :
    ∃ M ≥ 0, (∃ g, M = fun p => max ((pr p).det.G g) 0) ∧ ∃ C, ∀ l : ℕ,
      ∃ B : Balls (fun p => (pr p).chain.z) V M (fun p => Exact.graphOf K (pr p).det) (range fun g p => (pr p).det.G g) (exp (-l / 4)) l (l + C),
        ∀ j, ∃ L : (B.ball j).Lens (pr · |>.det.zFin v) (pr · |>.det.fieldMirror.zFin v), L.IsTrue (pr · |>.det) := by
  obtain ⟨⟨M, polar⟩, _, -, order⟩ := And.intro (isPolar hi two rot band smooth near one) band.strict.order
  have sum {p} (pos : 0 < (pr p).det.zFin v) (h : 0 < V p ∨ 0 < (pr p).det.fieldMirror.zFin v) : IsFinite (pr p).det ∧ HasSum (fun σ => graph (pr p).det σ * ψ σ) (8 * V p) := by
    have z := sharp_of_pos pos; have legs := legs_det (pr p)
    have z' : (pr p).det.mirror.z = 0 := h.elim (fun h => legs.2.trans ((band.legs p h).1 (legs.1.symm.trans z))) fun h =>
      (exists_graph (pr p).det_fixed pos h).elim fun _ h => (isFinite_of_graph (pr p).det_fixed h).2
    refine ⟨⟨z, z'⟩, ?_⟩
    convert (order p).finite ⟨z, z'⟩ using 1
    simp [z, z', good p pos N (by simp), good p pos A.d (by simp)]; ring
  refine exists_round hi two rot band smooth near one (fun B => ∃ L : B.Lens .., L.IsTrue _) fun B round => ?_
  obtain ⟨L, units, a, a0, node⟩ := round.exists_lens hi two rot polar ψ0 fun p pos => ⟨(pr p).det_fixed, good p pos 2 (by simp), (sum pos · |>.2)⟩
  have ⟨_, _, _, _, wide, ⟨E, E1, inner⟩, _⟩ := round
  have e : base n = 2 := by simp [base, two]
  have ratio ⦃p⦄ (w : 0 < B.wide p) : IsQuaternion (pr p).det ∧ (pr p).det.mirror.z ≤ 2 * (pr p).det.z := let ⟨_, lab, l, _⟩ := wide p w
    ⟨(isQuaternion_det hi two ((legs_det (pr p)).1 ▸ lab.pos.1) ((legs_det (pr p)).2 ▸ lab.pos.2.1)).1, by linarith [lab.pos.1]⟩
  refine ⟨L, ?_, ratio, ?_⟩
  · rw [units]; rintro _ (⟨g, ⟨f, unit⟩, rfl⟩ | ⟨j, rfl⟩)
    swap; · exact round.capped hi two rot j
    obtain ⟨F, G, pair, F0, G0, -, even⟩ := (exists_even hi two rot).choose_spec unit
    exact fun ρ k => capped_of_le (capped_pair e k pair F0 G0) fun p _ => by simpa [even] using le_mul_of_one_le_left (abs_nonneg ((pr (ρ p)).det.G g)) one_le_two
  obtain ⟨T, T0, theta⟩ := exists_isOrder_theta e
  obtain ⟨D, D0, decay⟩ := Wild.exists_decay (F := seedMap (base n)) (G := seedMap (base n)) (by simpa using isPair_seed) (by simp) (by simp)
  obtain ⟨S, ⟨first, second⟩, S0⟩ := (((Wild.eventually_single (n := base n) D0).and (Wild.eventually_single (n := base n) (exp_pos 1).le)).and (eventually_ge_atTop 0)).exists
  have s0 := step_pos (v := v); have M0 := polar.nonneg
  refine (eventually_theta near one (decays_profile (d := base n) 0).choose_spec.continuous (profile_pos e.le) (a := min a E⁻¹) (A := S * step v + 3 * (T + M))
    (by positivity)).mono fun C key p m => ?_
  have z := (pr p).det.z_nonneg; have z' := (pr p).det.zFin_nonneg v
  replace theta := theta 0 _ (pr p).det_fixed
  simp only [sub_zero, abs_zero, mul_zero, exp_zero, mul_one] at theta
  by_cases w : 0 < B.wide p
  · obtain ⟨_, -, x, y⟩ := (wide p w).elim fun _ lab => polar.labels lab.1.pos.1 lab.1.pos.2.1
    refine key (min_le_of_right_le ((inv_le_iff_one_le_mul₀' (by positivity)).2 (inner p w))) (depth_nonneg (pr p).det) (add_nonneg z z') ((theta.pole (ratio w).1).trans ?_)
      ((abs_of_nonpos (sub_nonpos.2 x)).trans_le ((neg_sub ..).trans_le ((sub_le_iff_le_add'.2 y).trans ?_))) <;> grw [(ratio w).2, ← sub_nonneg] <;> ring_nf <;> positivity
  obtain ⟨m, l⟩ := m.resolve_left w
  have ⟨y, le⟩ := m.resolve_left w; have x : 0 < (pr p).det.zFin v := by linarith
  refine key (min_le_of_left_le (node p w m l)) (graph_nonneg ..) (add_nonneg z z')
    ((first (pr p).det_fixed x y (theta.finite (sum x (.inr y)).1) fun σ => by simpa [theta_seed] using decay σ (.refl ..)).trans ?_)
    ((second (pr p).det_fixed x y (sum x (.inr y)).2 (abs_le_exp near ψ0 one)).trans ?_) <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

end FormsAsCovers.Summit.Far.Scales

import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.HalfBallUnits

noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open Grand NumberField Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch FormsAsCovers.Infinity.Pole Set Real
open FormsAsCovers.Graph (IsGauss base Pair)
open Grand.Limit (Divisors)

variable {P : Type}

structure Ball (z V : P → ℝ) (graph : P → ℂ) (units : Set (P → ℝ)) (w : ℝ) (l : ℕ) where
  β : ℂ
  (core wide : P → ℝ)
  y : ℕ → P → ℝ
  mem : ‖β‖ ∈ Icc 4⁻¹ 4
  unit (n) : y n ∈ units
  shape : ∀ C ∈ [core, wide], C ≤ z ∧ ∃ u : Fin 4 → P → ℝ, (∀ i, u i ∈ units) ∧ C = u 0 ⊓ u 1 ⊓ u 2 ⊓ u 3
  on ⦃p⦄ : 0 < wide p → ‖graph p - β‖ ≤ w ∧ l * z p < V p
  inside ⦃p⦄ : 0 < core p → wide p = z p ∧ ∀ n, z p ≤ y n p
  apart ⦃n p⦄ : 0 < wide p → -z p < 2 * y n p → wide p = z p
  mild : ∃ M, ∀ n p, 0 < wide p → M * z p < y n p → core p = z p
  narrow (n : ℕ) : ∃ M, ∀ p, 0 < wide p → y n p ≤ M * V p ∧ (M * z p < y n p → ‖graph p - β‖ ≤ 1 / (n + 1))
  alone ⦃n p⦄ : 0 < z p → 0 < V p → 0 < y n p → wide p = z p

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {K : Complexify (base n) 1} {c : P → Chain (base n)} {V : P → ℝ} {ψ : ℝ → ℝ} {M : ℝ}

variable (K c V ψ M) in
structure IsPolar : Prop where
  smooth : ContDiff ℝ 1 ψ
  near (σ) : ψ σ ≠ 0 → |σ| ≤ 1 / 5
  one : ψ ≤ 1
  nonneg : 0 ≤ M
  labels ⦃p⦄ : 0 < (c p).z → 0 < (c p).mirror.z → ∃ x, Labels K (c p) x ∧ 8 * V p ≤ depth (c p) * ψ (spot (c p)) ∧
    depth (c p) * ψ (spot (c p)) ≤ 8 * V p + M * ((c p).z + (c p).mirror.z)
  meet ⦃p⦄ : 0 < (c p).z → 0 < V p → 0 < (c p).mirror.z

variable (K c V) in
abbrev TrueBall (l : ℕ) := Ball (fun p => (c p).z) V (Exact.graphOf K <| c ·) (range fun g p => (c p).G g) (exp (-l / 4)) l

variable (ψ) in
def IsRound {l} (B : TrueBall K c V l) : Prop := ∃ γ : ℂ, ‖γ‖ ∈ Icc (89 / 100) (28 / 25) ∧ B.β = slant (γ, 0) ∧ 0 < ψ (-log (‖γ‖ ^ 2)) ∧
  (∀ p, 0 < B.wide p → ∃ x, Labels K (c p) x ∧ 3 * (c p).mirror.z ≤ 4 * (c p).z ∧ Near γ (1 / 200) x) ∧
  (∃ E ≥ 1, ∀ p, 0 < B.wide p → 1 ≤ E * ψ (spot (c p))) ∧ ∀ i : ℕ, ∃ Λ r, ∃ δ ≤ (1 / (i + 1) : ℝ), ∃ u, B.y i = u ∘ c ∧ IsStep K Λ γ δ r u

set_option maxHeartbeats 800000 in
theorem IsPolar.exists_ball (h : IsPolar K c V ψ M) : ∃ C : ℕ, 0 < C ∧ ∀ ⦃l : ℕ⦄ ⦃γ s⦄, HalfBallBeyondDepth ψ (8 * (l + C)) γ s → ∃ B : TrueBall K c V l,
    IsRound ψ B ∧ ∀ ⦃p x⦄, Labels K (c p) x → Near γ (2 * s) x → B.core p = (c p).z := by
  obtain ⟨Λ, Λ1, step⟩ := exists_step K
  obtain ⟨A, eA⟩ := Exact.exists_anomaly (base n)
  obtain ⟨D, sunk, D1⟩ := ((eventually_halfBallBeyondDepth h.near h.one h.smooth (Λ := 2 * Λ ^ 3) (by linarith [one_le_pow₀ (n := 3) Λ1])).and (eventually_ge_atTop 1)).exists
  have M0 := h.nonneg
  obtain ⟨C, l₁, l₂⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (D + M + 1)).and
    ((tendsto_exp_neg_atTop_nhds_zero.const_mul (4 * D * Λ ^ 3)).eventually_le_const (u := 1) (by simp)))).exists
  have C0 : (0 : ℝ) < C := by linarith
  refine ⟨C, mod_cast C0, fun l γ s deep => ?_⟩
  have l0 := l.cast_nonneg (α := ℝ); have s0 := deep.1
  obtain ⟨size, tiny, -⟩ := deep.le h.near h.one (by positivity)
  obtain ⟨small, sunk⟩ := sunk deep (by linarith)
  let r (i : ℕ) := 2 * Λ ^ i * s
  have up : Monotone r := fun _ _ _ => by dsimp [r]; gcongr
  have next i : Λ * r i = r (i + 1) := by dsimp [r]; ring
  have r0 i : 0 < r i := by positivity
  have ratio {p x} (lab : Labels K (c p) x) (near : Near γ (r 3) x) : 10 * (c p).mirror.z ≤ 13 * (c p).z ∧ (c p).z ≤ 2 * (c p).mirror.z := by
    obtain ⟨lo, hi⟩ := (sunk near le_rfl).2.1
    have := lab.pos.2.1
    rw [← lab.ratio]; exact ⟨by grw [← lo, ← sq_nonneg (height x)]; linarith, by grw [hi, show height x ≤ 1 / 200 from near.1.trans small]; linarith⟩
  let G (g) (p : P) := (c p).G g
  let cut (u : Chain (base n) → ℝ) := G A ⊓ G ((2 : ℝ) • Test.mirror A) ⊓ G ((40 : ℝ) • A - (30 : ℝ) • Test.mirror A) ⊓ u ∘ c
  have value u p : cut u p = min (min (min ((c p).G A) (2 * (c p).mirror.G A)) (40 * (c p).G A - 30 * (c p).mirror.G A)) (u (c p)) := by simp [cut, G, Chain.mirror_G]
  have low u p : cut u p ≤ (c p).z := by have := eA (c p); rw [value]; clear * - this; grind
  have holds {i δ u p} (k : IsStep K Λ γ δ (r i) u) (q : 0 < cut u p) : ∃ x, Labels K (c p) x ∧ 3 * (c p).mirror.z ≤ 4 * (c p).z ∧ Near γ (r (i + 1)) x := by
    obtain ⟨z, z', le, pos⟩ : 0 < (c p).z ∧ 0 < (c p).mirror.z ∧ 3 * (c p).mirror.z ≤ 4 * (c p).z ∧ 0 < u (c p) := by
      have a := eA (c p); have b := eA (c p).mirror; rw [value] at q; clear * - a b q; grind
    exact (h.labels z z').imp fun x lab => ⟨lab.1, le, next i ▸ (k.near lab.1 le).2.1 (by linarith)⟩
  have flat {i δ u p x} (k : IsStep K Λ γ δ (r i) u) (le : i ≤ 3) (lab : Labels K (c p) x) (near : Near γ (r i) x) : cut u p = (c p).z := by
    have r := ratio lab (near.mono (up le)); have k := (k.near lab (by linarith [lab.pos.1])).1 near
    have a := eA (c p); have b := eA (c p).mirror; have z := lab.pos.1; rw [value]; clear * - a b r k z; grind
  have each (i : ℕ) (le : i < 3) {δ} (p : 0 < δ) (q : δ ≤ r i) := step size p q ((next i).trans_le ((up le).trans small))
  obtain ⟨u, first⟩ := each 0 (by simp) (r0 0) le_rfl
  obtain ⟨v, last⟩ := each 2 (by simp) (r0 2) le_rfl
  have half : s ≤ r 1 := le_trans (by dsimp [r]; linarith) (up zero_le_one)
  choose y mid using fun n : ℕ => each 1 (by simp) (δ := min s (1 / (n + 1) / D / 2)) (by positivity) ((min_le_left ..).trans half)
  have shape {δ r u} (k : IsStep K Λ γ δ r u) : ∃ f : Fin 4 → P → ℝ, (∀ i, f i ∈ range G) ∧ cut u = f 0 ⊓ f 1 ⊓ f 2 ⊓ f 3 := by
    obtain ⟨g, rfl⟩ := k.unit
    exact ⟨G ∘ ![A, (2 : ℝ) • Test.mirror A, (40 : ℝ) • A - (30 : ℝ) • Test.mirror A, g], fun _ => ⟨_, rfl⟩, rfl⟩
  have deeper {p} (q : 0 < cut v p) : (l + 1) * (c p).z ≤ V p := by
    obtain ⟨x, lab, -, near⟩ := holds last q
    obtain ⟨-, le, big⟩ := (sunk near le_rfl).2.2 lab.pos.2.2
    have := (h.labels lab.pos.1 lab.pos.2.1).choose_spec.2.2; have z := lab.pos.1
    grw [(lab.order le).1, (lab.order le).2, mul_assoc, ← big, ← l₁, show (c p).mirror.z ≤ 2 * (c p).z by linarith [ratio lab near]] at this
    linarith [mul_nonneg z.le M0, mul_pos z (one_pos.trans_le D1)]
  have alone ⦃n p⦄ (z : 0 < (c p).z) (on : 0 < V p) (pos : 0 < y n (c p)) : cut v p = (c p).z := by
    obtain ⟨x, lab, le, -⟩ := h.labels z (h.meet z on)
    obtain ⟨deep, ne⟩ := mul_ne_zero_iff.1 (le.trans_lt' (mul_pos (by simp) on)).ne'
    have low : height x ≤ ‖x.1 0 0‖ := not_lt.1 fun l => deep (by rw [lab.depth_eq, max_eq_right (div_le_one_of_le₀ l.le lab.pos.2.2.le), log_one, mul_zero])
    have near := (abs_le.1 (h.near _ ne)).2; have := log_le_sub_one_of_pos (pow_pos (lab.pos.2.2.trans_le low) 2); have z' := lab.pos.2.1
    rw [(lab.order low).2] at near
    refine flat last (by simp) lab (next 1 ▸ ((mid n).near lab ?_).2.1 (by linarith))
    grw [← lab.ratio, ← sq_nonneg (height x), ← show 4 / 5 ≤ ‖x.1 0 0‖ ^ 2 by linarith]; linarith
  obtain ⟨E, E1, bounded⟩ : ∃ E ≥ (1 : ℝ), log (2 / r 3) ≤ E := ⟨_, le_max_left .., le_max_right ..⟩
  have inner p (q : 0 < cut v p) : 1 ≤ E * ψ (spot (c p)) := by
    obtain ⟨x, lab, -, near⟩ := holds last q
    have tall : height (x.1, fun _ => 1, fun _ => (r 3 : ℝ)) = r 3 := by simp [height, (r0 3).le]
    obtain ⟨-, ⟨-, hi⟩, top⟩ := sunk (x := (x.1, fun _ => 1, fun _ => (r 3 : ℝ))) ⟨tall.le, near.2⟩ le_rfl
    obtain ⟨-, fits, top⟩ := (tall ▸ top) (r0 3)
    have d0 := (r0 3).trans_le fits; have := r0 3
    have pos := pos_of_mul_pos_right (top.trans_lt' (by linarith)) (log_nonneg ((one_le_div (r0 3)).2 fits))
    rw [(lab.order (near.1.trans fits)).2]
    exact le_trans (by linarith) (top.trans (mul_le_mul_of_nonneg_right (le_trans (by gcongr; linarith) bounded) pos.le))
  have c0 : 0 < ‖γ‖ := s0.trans_le deep.2.1
  refine ⟨⟨slant (γ, 0), cut u, cut v, (y · ∘ c), ?_, fun n => (mid n).unit.imp fun _ e => by rw [e]; rfl,
    List.forall_mem_cons.2 ⟨⟨low u, shape first⟩, List.forall_mem_singleton.2 ⟨low v, shape last⟩⟩, fun p q => ?_, fun p q => ?_, fun n p q pos => ?_,
    ⟨2 * Λ * (r 1 / s) ^ 2, fun n p q pos => ?_⟩, fun n => ?_, alone⟩,
    ⟨γ, size, rfl, pos_of_mul_pos_right (deep.2.2.trans_lt' (by positivity)) (log_nonneg ((one_le_div s0).2 deep.2.1)),
      fun p q => (holds last q).imp fun _ k => ⟨k.1, k.2.1, k.2.2.mono small⟩, ⟨E, E1, inner⟩,
      fun n => ⟨_, _, _, (min_le_right ..).trans (by grw [← D1]; simp; positivity), (y n), rfl, mid n⟩⟩, fun p x lab near => flat first (by simp) lab (by simpa [r])⟩
  · rw [show ‖slant (γ, 0)‖ = (‖γ‖ ^ 6)⁻¹ by simp [slant]; field_simp]
    exact ⟨by grw [size.2]; norm_num, by grw [← size.1]; norm_num⟩
  · obtain ⟨x, lab, -, near⟩ := holds last q
    refine ⟨lab.graph ▸ (sunk near le_rfl).1.trans ?_, by linarith [deeper q, lab.pos.1]⟩
    dsimp [r]; grw [tiny, show -(8 * (l + C : ℝ)) ≤ -C + -l / 4 by linarith, exp_add]
    linarith [mul_le_mul_of_nonneg_right l₂ (exp_pos (-l / 4)).le]
  · obtain ⟨x, lab, le, near⟩ := holds first q
    exact ⟨flat last (by simp) lab (near.mono (up (by simp))), fun n => ((mid n).near lab le).1 near⟩
  · obtain ⟨x, lab, le, -⟩ := holds last q
    exact flat last (by simp) lab (next 1 ▸ ((mid n).near lab le).2.1 pos)
  · obtain ⟨x, lab, le, -⟩ := holds last q
    exact flat first (by simp) lab (by simpa [r] using ((mid n).near lab le).2.2 s ⟨min_le_left .., half⟩ pos)
  obtain ⟨B, pole⟩ := (mid n).pole
  obtain ⟨T, t₁, t₂⟩ := ((eventually_ge_atTop (|B| * (E * (8 + 3 * M) + 3))).and (eventually_ge_atTop (2 * Λ * (r 1 / min s (1 / (n + 1) / D / 2)) ^ 2))).exists
  refine ⟨T, fun p q => ?_⟩
  obtain ⟨x, lab, le, near⟩ := holds last q
  obtain ⟨z, z', t⟩ := lab.pos
  refine ⟨?_, fun pos => lab.graph ▸ (sunk (((mid n).near lab le).2.2 _ ⟨le_rfl, (min_le_left ..).trans half⟩ (lt_of_le_of_lt (by gcongr) pos))
    (by grw [min_le_left, ← one_le_pow₀ (n := 3) Λ1]; simp)).1.trans (by grw [min_le_right]; exact le_of_eq (by field_simp))⟩
  have above : (c p).z ≤ V p := by linarith [deeper q, mul_nonneg l0 z.le]
  have sum : (c p).z + (c p).mirror.z ≤ 3 * V p := by linarith
  have := depth_nonneg (c p); have top := inner p q; have pos := pos_of_mul_pos_right (one_pos.trans_le top) (zero_le_one.trans E1)
  have : depth (c p) ≤ E * (8 * V p + M * (3 * V p)) := by
    grw [← sum, ← (h.labels z z').choose_spec.2.2, mul_left_comm, ← top, mul_one]
  have V0 := z.trans_le above
  grw [Function.comp_apply, pole lab (by linarith [(sunk near le_rfl).2.1.1]), le_abs_self B, this, sum, ← t₁]; linarith

theorem IsPolar.exists_balls (h : IsPolar K c V ψ M) : ∃ C : ℕ, ∀ l : ℕ, ∀ η > 0, ∃ (J : Type) (_ : Finite J) (B : J → TrueBall K c V l),
    (∀ j, IsRound ψ (B j)) ∧ ∀ p, 0 < (c p).z → 0 < (c p).mirror.z → (l + C) * (c p).z ≤ V p → η * depth (c p) ≤ V p → ∃ j, (B j).core p = (c p).z := by
  obtain ⟨C, C0, ball⟩ := h.exists_ball
  refine ⟨C, fun l η η0 => ?_⟩
  obtain ⟨L, L0, e⟩ : ∃ L > (0 : ℝ), 8 * (l + C : ℝ) = L := ⟨_, by positivity, rfl⟩
  replace ball := e ▸ @ball l
  let S := {q : ℂ × ℝ | HalfBallBeyondDepth ψ L q.1 q.2 ∧ η ≤ ψ (-log (‖q.1‖ ^ 2))}
  have size {q} (m : q ∈ S) := (m.1.le h.near h.one L0).1
  obtain ⟨net, sub, fin, cover⟩ := Metric.finite_approx_of_totallyBounded (s := S) ((isCompact_closedBall 0 2).totallyBounded.subset fun q m =>
    mem_closedBall_zero_iff.2 (max_le (by linarith [(size m).2]) (by linarith [(size m).2, m.1.2.1, norm_of_nonneg m.1.1.le]))) (exp (-(L / η)) / 2) (by positivity)
  choose B round flat using fun q : net => ball (γ := q.1.1) (s := max q.1.2 (exp (-(L / η)) / 2)) <| max_rec' _ (sub q.2).1 <| by
    have big : 1 / 2 ≤ ‖q.1.1‖ := by linarith [(size (sub q.2)).1]
    refine ⟨by positivity, by linarith [exp_le_one_iff.2 (neg_nonpos.2 (div_pos L0 η0).le)], ?_⟩
    have := η0.trans_le (sub q.2).2
    grw [← big, Real.exp_neg, show 1 / 2 / ((exp (L / η))⁻¹ / 2) = exp (L / η) by field_simp, log_exp, ← (sub q.2).2, div_mul_cancel₀ _ η0.ne']
  refine ⟨net, fin, B, round, fun p z z' deep margin => ?_⟩
  obtain ⟨x, lab, le, -⟩ := h.labels z z'
  have V0 : 0 < V p := lt_of_lt_of_le (by positivity) deep
  have d0 := (depth_nonneg (c p)).lt_of_ne' fun e => by rw [e] at le; linarith
  have low : height x ≤ ‖x.1 0 0‖ := le_of_not_ge fun l => d0.ne' (by rw [lab.depth_eq, max_eq_right (div_le_one_of_le₀ l (norm_nonneg _)), log_one, mul_zero])
  rw [(lab.order low).2] at le
  obtain ⟨q, m, near⟩ := mem_iUnion₂.1 (@cover (x.1 0 0, height x) ⟨⟨lab.pos.2.2, low, le_of_mul_le_mul_left (by rw [← mul_assoc, ← (lab.order low).1, ← e]; linarith) z⟩,
    le_of_mul_le_mul_left (by linarith) d0⟩)
  obtain ⟨a, b⟩ := max_lt_iff.1 (Metric.mem_ball.1 near)
  have l₁ := le_max_left q.2 (exp (-(L / η)) / 2); have l₂ := le_max_right q.2 (exp (-(L / η)) / 2)
  exact ⟨⟨q, m⟩, flat _ lab ⟨by linarith [(abs_lt.1 b).2], 1, by simp, by rw [Pi.one_apply, map_one, mul_one, ← dist_eq_norm]; linarith [(sub m).1.1]⟩⟩

theorem isPolar [Divisors P] [NeZero n] [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rot : K.rot = Graph.GraphBandOrders.acting (base n) i) {N o ε}
    {pr : P → Pair n} {A : Exact.TubeFamily N pr ε} (band : A.IsBand o ψ V) (smooth : ContDiff ℝ 1 ψ) (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (one : ψ ≤ 1) :
    ∃ M, IsPolar (n := n) K (fun p => (pr p).det) V ψ M := by
  obtain ⟨M, M0, pole⟩ := band.strict.pole
  have A0 := A.nonneg
  refine ⟨M + (A.M + 4), smooth, near, one, by positivity, fun p z z' => (exists_labels hi two rot (pr p).det_fixed z z').imp fun x lab => ⟨lab, ?_⟩,
    fun p z on => have legs := legs_det (pr p); (pr p).det.mirror.z_nonneg.lt_of_ne' fun e => z.ne' (legs.1.trans ((band.legs p on).2 (legs.2.symm.trans e)))⟩
  obtain ⟨a, b⟩ := pole p (isQuaternion_det hi two ((legs_det (pr p)).1 ▸ z) ((legs_det (pr p)).2 ▸ z')).1
  dsimp at a b; constructor <;> linarith [mul_nonneg A0 z.le, mul_nonneg A0 z'.le]

end FormsAsCovers.Summit.Far.Scales

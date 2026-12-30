import Gln.GaussianModel.AllRanks.Chart.Linear
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Slope

namespace Grand.Chart
open MeasureTheory Matrix Set Tube Limit Label
variable {n : ℕ} [HasField n] {P 𝕜 : Type} [Setting n P] [RCLike 𝕜] {N : Window} {U U' : Chart n N} {c : Chain n} {x : Coord n} {t : ℝ} {k : ℤ} {D D' w w' : P → 𝕜}
  {g : Matrix (Fin n) (Fin n) ℝ}

variable (U) in
def HasSharp : Prop := ∃ g, Coord.mk g 0 0 ∈ U.box

theorem IsSharp.hasSharp (h : U.IsSharp c) : U.HasSharp := ⟨_, h.point_mem⟩

theorem HasSharp.mem (h : U.HasSharp) (hx : x ∈ U.box) : .mk x.g 0 0 ∈ U.box := by
  obtain ⟨g, h⟩ := h
  refine ⟨⟨by simpa using .zero, by simpa using .zero⟩, Coord.norm_le (radius_pos U.box.height_pos).le (fun i j => ?_) (fun i j => ?_) fun i j => ?_⟩
  · simpa using (Coord.abs_g_le _ i j).trans hx.2
  · simpa using (Coord.abs_q_le _ i j).trans h.2
  · simpa using (Coord.abs_q'_le _ i j).trans h.2

theorem HasSharp.point_mem (h : U.HasSharp) (c) : U.point c ∈ U.box := let ⟨_, m, e⟩ := U.exists_g c; by rw [point, e]; exact h.mem m

theorem det_ne_zero_of_mem (m : .mk g 0 0 ∈ U.box) : g.det ≠ 0 := by
  simpa [Coord.density_sharp (Coord.q_mk g 0 0) (Coord.q'_mk ..)] using Coord.density_pos (Box.proper m).posDef

theorem density_of_mem (m : .mk g 0 0 ∈ U.box) : (U.datum.ball (.mk g 0 0)).density = Nat.card U.datum.tors * |g.det|⁻¹ := by
  rw [Datum.density_ball _ (Box.proper m), Coord.density_sharp (Coord.q_mk ..) (Coord.q'_mk ..), Coord.g_mk]

theorem HasSharp.isLabel (h : U.HasSharp) {f : ℝ → 𝕜} (d : ∀ Δ > 0, ContDiffAt ℝ 2 f Δ) : U.IsLabel fun p : P => f (U.ball (chain p)).density := by
  simp only [show ∀ c, (U.ball c).density = _ from fun c => density_of_mem (h.point_mem c)]
  refine U.isLabel_g (w := fun g => f (Nat.card U.datum.tors * |g.det|⁻¹)) fun x hx => ?_
  have z := det_ne_zero_of_mem (h.mem hx)
  have det : ContDiff ℝ 2 fun x : Coord n => x.g.det := by simp only [det_apply']; fun_prop
  exact (d _ (mul_pos (Nat.cast_pos.2 Nat.card_pos) (by positivity))).comp x (contDiffAt_const.mul ((det.contDiffAt.abs z).inv (abs_ne_zero.2 z)))

theorem z_mul_of_unclean (hD : U.Supports D) (h : ¬U.datum.Clean) : cls (z : P → ℝ) * cls D = 0 :=
  (livesOn_cls z).mul_eq_zero fun p hp => hD.eq_zero (not_not.1 fun a => h (clean_of_pos (U.mem_patch a) ((chain p).z_nonneg.lt_of_ne' hp)))

theorem z_mul_of_blurred (hD : U.Supports D) (h : ¬U.HasSharp) : cls (z : P → ℝ) * cls D = 0 :=
  livesOn_z.mul_eq_zero fun _ s => not_not.1 fun ne => h (isSharp_of_ne hD ne s).hasSharp

theorem z'_mul {M : ℕ} [NeZero M] {U : Chart n (.sym M)} (hD : U.Supports D) (t : Tame D') (e : ∀ p, z p = 0 → D' p = (U.ball (chain p)).density * D p) :
    cls (z' : P → ℝ) * cls D = cls (z : P → ℝ) * cls D' := by
  have both {p : P} (m : U.time (chain p) ≠ 0) : z' p = 0 ↔ z p = 0 := (chain p).mirror_z_eq_zero (inTube (U.mem_patch m))
  by_cases hs : U.HasSharp
  swap
  · have zero (p) (s : z p = 0) : D p = 0 := not_not.1 fun ne => hs (isSharp_of_ne hD ne s).hasSharp
    rw [livesOn_z'.mul_eq_zero fun p s => not_not.1 fun ne => ne (zero p ((both (mt hD.eq_zero ne)).1 s)),
      livesOn_z.mul_eq_zero fun p s => by rw [e p s, zero p s, mul_zero]]
  have l : U.IsLabel fun p : P => ((U.ball (chain p)).density : 𝕜) := (hs.isLabel fun _ _ => contDiffAt_id).ofReal
  rw [livesOn_z.congr t (l.mul hD).tame e]
  by_cases cl : U.datum.Clean
  swap
  · rw [z_mul_of_unclean (l.mul hD) cl]
    exact (livesOn_cls z').mul_eq_zero fun p hp => hD.eq_zero <| not_not.1 fun a =>
      cl (clean_of_pos (U.mem_patch a) ((chain p).z_nonneg.lt_of_ne' (mt (both a).2 hp)))
  have coe {u : P → ℝ} (t : Tame u) : (Tame fun p => (u p : 𝕜)) ∧ cls (fun p => (u p : 𝕜)) = cls u :=
    have t : Tame fun p => (u p : 𝕜) := t.map (RCLike.ofRealLI (K := 𝕜)).toLinearMap
    ⟨t, by simp [t.cls_parts]⟩
  obtain ⟨t₁, e₁⟩ := coe (isConvex_zp' M).tame
  obtain ⟨t₂, e₂⟩ := coe (isConvex_fibreWeight M).tame
  have := slope_of_avoids hD l t₁ t₂ (fun p _ ne => (mul_eq_zero.1 ((chain p).z_mul_fibreWeight M)).resolve_right (by simpa using ne)) fun p m => by
    by_cases s : z p = 0
    · rw [mirror_fibreWeight ⟨U.mem_patch m, s⟩ cl, RCLike.ofReal_mul]
    · simp [(mul_eq_zero.1 ((chain p).z_mul_fibreWeight M)).resolve_left s, (mul_eq_zero.1 ((chain p).mirror.z_mul_fibreWeight M)).resolve_left (mt (both m).1 s)]
  rw [e₁, e₂, class_fibreWeight (NeZero.ne M), cls_zp' (NeZero.ne M), mul_smul_comm, mul_smul_comm] at this
  have one : 1 < M := (Nat.one_lt_pow_iff two_ne_zero).1 (lt_of_lt_of_le (by norm_num) U.three_le)
  linear_combination smul_right_injective _ (Complex.ofReal_ne_zero.2 (Real.log_pos (Nat.one_lt_cast.2 one)).ne') this

theorem HasSharp.density_close (hs : U.HasSharp) (hs' : U'.HasSharp) (m : c ∈ U.patch) (s : 0 < c.z) (m' : U'.Meets c t x) :
    (c.ball N t).density ≤ 103 / 100 * U.density ∧ U.density ≤ 103 / 100 * (c.ball N t).density := by
  obtain ⟨τ, y, m⟩ := m
  have e := m.ball_flow ((t - τ) / c.z)
  rw [mul_div_cancel₀ _ s.ne', add_sub_cancel, m'.ball] at e
  obtain ⟨γ, e, -⟩ := (Datum.ball_eq_iff m'.proper (m.proper.flow (Real.exp_pos _))).1 e
  have eg : Coord.mk y.g 0 0 = (Coord.mk x.g 0 0).act γ := by ext1 <;> simp; simpa using congrArg Coord.g e
  have a := density_near (hs.mem m.mem)
  rw [Datum.density_ball _ (Box.proper (hs.mem m.mem)), eg, Coord.density_act, (m.clean s).1] at a
  rw [m'.ball, Datum.density_ball _ m'.proper, (m'.clean s).1]
  simp only [AddSubgroup.card_bot, Nat.cast_one, one_mul] at a ⊢
  have := Coord.density_pos m'.proper.posDef
  constructor <;> linarith [Box.density_le m'.mem (hs'.mem m'.mem), Box.density_le (hs'.mem m'.mem) m'.mem, a.1, a.2]

variable (P 𝕜 U U') in
theorem ball_eq_or : (∀ c, U.IsSharp c → U'.IsSharp c → U'.ball c = U.ball c) ∨
    ∀ {D D' : P → 𝕜}, U.Supports D → U'.Supports D' → cls (z : P → ℝ) * cls D * cls D' = 0 := by
  refine or_iff_not_imp_left.2 fun ne D D' hD hD' => ?_
  by_cases hs : U.HasSharp
  swap; · rw [z_mul_of_blurred hD hs, zero_mul]
  by_cases hs' : U'.HasSharp
  swap; · rw [mul_right_comm, z_mul_of_blurred hD' hs', zero_mul]
  refine ((livesOn_cls z).mul_cls D).mul_eq_zero fun p hp => hD'.eq_zero <| not_not.1 fun m => ne fun c s s' => ?_
  obtain ⟨t, x, m⟩ := U'.mem_patch m
  obtain ⟨a, b⟩ := hs.density_close hs' (U.mem_patch (mt hD.eq_zero hp.2)) ((chain p).z_nonneg.lt_of_ne' hp.1) m
  rw [m.ball] at a b
  obtain ⟨a₁, b₁⟩ := density_near m.mem
  obtain ⟨a₂, b₂⟩ := density_near s'.point_mem
  refine s'.meets_enter.ball.symm.trans ((s.meets_enter.ball_eq s.z_eq s'.meets_enter.time ?_ ?_).trans s.meets_enter.ball) <;>
    rw [s'.meets_enter.ball] <;> linarith

theorem z_mul_label (hD : U.Supports D) (hD' : U'.Supports D') (hw : U.IsLabel w) (hw' : U'.IsLabel w')
    (e : ∀ p, U.IsSharp (chain p) → U'.IsSharp (chain p) → U'.ball (chain p) = U.ball (chain p) → w' p = w p) :
    cls (z : P → ℝ) * cls D * cls (fun p => w' p * D' p) = cls (z : P → ℝ) * cls (fun p => w p * D p) * cls D' := by
  obtain h | h := ball_eq_or P 𝕜 U U'
  swap; · rw [h hD (hw'.mul hD'), h (hw.mul hD) hD']
  refine z_slope hD hw (hw'.mul hD').tame hD'.tame (.of_zero fun p s => ?_)
  by_cases ne : D' p = 0; · simp [ne]
  have s' := isSharp_of_ne hD' ne s.z_eq
  rw [e p s s' (h _ s s'), sub_self]

theorem z_mul_total_far (hD : U.Supports D) {W : AtomicBall n N → ℝ} {R : ℝ} (b : ∀ B, |W B| ≤ 1) (height : ∀ B, W B ≠ 0 → B.HeightLE R)
    (far : ∀ B : AtomicBall n N, B.density ≤ 103 / 100 * U.density ∧ U.density ≤ 103 / 100 * B.density → W B = 0) :
    cls (z : P → ℝ) * cls D * cls (fun p : P => (chain p).total N W) = 0 := by
  classical
  by_cases hs : U.HasSharp
  swap; · rw [z_mul_of_blurred hD hs, zero_mul]
  by_cases t : Tame fun p : P => (chain p).total N W
  swap; · rw [cls_of_not_tame t, mul_zero]
  let s := (indices n N (2 * R)).filter fun i => ¬(Chart.of U.three_le i).HasSharp
  rw [((livesOn_cls z).mul_cls D).congr t ((Tame.sum (s := s) fun i _ => (Chart.of U.three_le i).tame_time P).clip t) fun p hp => (clamp_eq_self_of_abs_le ?_).symm]
  · refine (livesOn_z.mul_right _).mul_eq_zero fun p hp => ?_
    rw [Finset.sum_eq_zero (s := s) fun i hi => not_not.1 fun ne => (Finset.mem_filter.1 hi).2 (IsSharp.hasSharp ⟨mem_patch _ ne, hp⟩), clamp_zero_left]
  have int (i) (_ : i ∈ s) := (Chart.of U.three_le i).integrableOn (continuousOn_const (c := (1 : ℝ))) (chain p)
  simp only [time, E]
  rw [Tube.total_eq (not_not.1 fun ne => (chain p).dim_ne_zero ((height _ ne).rank_eq.symm.trans AtomicBall.rank_zero)), ← integral_finsetSum s int]
  refine norm_integral_le_of_norm_le (G := ℝ) (integrable_finsetSum s int) (ae_restrict_of_forall_mem ((chain p).isOpen_times _).measurableSet fun t ht => ?_)
  simp only [smul_eq_mul, mul_one]
  by_cases ne : W ((chain p).ball N t) = 0
  · rw [ne, norm_zero]; exact Finset.sum_nonneg fun _ _ => ω_nonneg ..
  refine (b _).trans (((Finset.sum_filter_of_ne fun i _ m => ?_).trans (cover_eq_sum U.three_le _ _).symm).trans (cover_eq_one (height _ ne) le_rfl)).ge
  intro hs'
  obtain ⟨x, m⟩ := exists_meets ht m
  exact ne (far _ (hs.density_close hs' (U.mem_patch (mt hD.eq_zero hp.2)) ((chain p).z_nonneg.lt_of_ne' hp.1) m))

variable (U) in
theorem exists_adapted (k : ℤ) : ∃ j, U.Adapted j ∧ ∀ Δ, Δ ≤ 103 / 100 * U.density ∧ U.density ≤ 103 / 100 * Δ → stepAt k Δ = stepAt j Δ := by
  obtain ⟨a, b⟩ := U.index_spec
  have := U.density_pos
  have mono {i j : ℤ} (h : i ≤ j) : (11 / 10 : ℝ) ^ i ≤ (11 / 10) ^ j := zpow_le_zpow_right₀ (by norm_num) h
  obtain l | l := lt_or_ge k U.index
  · have zero {k} (l : k < U.index) {Δ} (h : U.density ≤ 103 / 100 * Δ) : stepAt k Δ = 0 := Tube.stepAt_eq_zero <| by
      have := mono (Int.add_one_le_of_lt l)
      rw [zpow_add_one₀ (by norm_num)] at this; linarith
    exact ⟨U.index - 1, U.adapted (by omega) (by omega), fun Δ h => by rw [zero l h.2, zero (by omega) h.2]⟩
  obtain l' | l' := lt_or_ge k (U.index + 2); · exact ⟨k, U.adapted (by omega) (by omega), fun _ _ => rfl⟩
  have one {k} (l : U.index + 2 ≤ k) {Δ} (h : Δ ≤ 103 / 100 * U.density) : stepAt k Δ = 1 := Tube.stepAt_eq_one <| by
    have := mono l
    rw [zpow_add₀ (by norm_num), zpow_two] at this; linarith
  exact ⟨U.index + 2, U.adapted (by omega) (by omega), fun Δ h => by rw [one l' h.1, one le_rfl h.1]⟩

theorem IsSharp.total_exactCut (h : U.IsSharp c) (A : U.Adapted k) : c.total N (exactCut N k 0) = U.cutTime k c := by
  simpa [-exactCut_zero] using h.total_cut A 0 (W := fun _ => 1) (by simp)

variable (P U) in
theorem exists_cut (k : ℤ) : ∃ x : P → ℝ, Tame x ∧ (∀ p, U.IsSharp (chain p) → x p = U.cutTime k (chain p)) ∧
    ∀ {𝕜 : Type} [RCLike 𝕜] {D : P → 𝕜} {u : P → ℝ}, U.Supports D → Tame u → (∀ p, z p = 0 → D p ≠ 0 → u p = (chain p).total N (exactCut N k 0)) →
      cls (z : P → ℝ) * cls D * cls u = cls (z : P → ℝ) * cls D * cls x := by
  obtain ⟨j, A, same⟩ := U.exists_adapted k
  obtain ⟨R, hR, rk, rj⟩ : ∃ R, U.height ≤ R ∧ InReach n N R k 0 ∧ InReach n N R j 0 :=
    ⟨_, le_max_left _ _, inReach_of_le (le_max_right _ _), A.inReach (le_max_left _ _)⟩
  have basic (k) := basic_basicCut (n := n) (R := fun _ : Unit => 0) (N := fun _ => N) (k := fun _ => k) (a := fun _ => 0) (.const _) (.const R) (.const _) (.const _)
  have tame (k) : Tame fun p : P => (chain p).total N (basicCut N R k 0) := ((basic k).bounded_total P).tame ()
  have eq {k} (r : InReach n N R k 0) {c : Chain n} (m : c ∈ U.patch) : c.total N (basicCut N R k 0) = c.total N (exactCut N k 0) :=
    total_congr (by rw [basicCut_origin c.dim_ne_zero, exactCut_origin c.dim_ne_zero]) fun _ => r.basicCut_eq (mem_reach m hR)
  refine ⟨_, tame j, fun p s => ?_, fun {𝕜} _ D u hD tu e => ?_⟩
  · obtain ⟨a, b⟩ := density_near s.point_mem
    have := U.density_pos
    rw [eq rj s.mem, s.total_exactCut A, cutTime, cutTime, Chart.ball, same _ ⟨by linarith, by linarith⟩]
  rw [(livesOn_z.mul_cls D).congr tu (tame k) fun p hp => (e p hp.1 hp.2).trans (eq rk (isSharp_of_ne hD hp.2 hp.1).mem).symm, ← sub_eq_zero, ← mul_sub,
    ← cls_sub (tame k) (tame j), cls_congr fun p => (total_sub ((basic k).converges () p) ((basic j).converges () p)).2.symm]
  simp only [basicCut_sub, exactCut_zero]
  refine z_mul_total_far hD (fun B => ?_) (fun B ne => heightLE_of_plateau (left_ne_zero_of_mul ne)) fun B h => by rw [same _ h, sub_self, mul_zero]
  rw [abs_mul, abs_of_nonneg (plateau_nonneg ..)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (plateau_le_one ..)).trans (abs_sub_le_of_nonneg_of_le (stepAt_nonneg ..) (stepAt_le_one ..) (stepAt_nonneg ..) (stepAt_le_one ..))

end Grand.Chart

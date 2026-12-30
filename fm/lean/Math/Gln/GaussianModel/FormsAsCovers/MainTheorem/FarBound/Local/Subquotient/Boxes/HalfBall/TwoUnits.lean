import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.Main

noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open Filter Set
open scoped ContDiff

variable {P Q : Type} {z V e e' : P → ℝ} {graph : P → ℂ} {𝒰 : Set (P → ℝ)} {w : ℝ} {l : ℕ} (B : Ball z V graph 𝒰 w l)

variable (e e') in
def Ball.Region (p : P) : Prop := 0 < B.wide p ∨ 0 < e' p ∧ 2 * e' p ≤ 3 * e p

variable (e e') in
structure Ball.Lens where
  γ : ℂ
  r : ℝ
  D : P → NNReal
  b : P → ℂ
  units : Set (P → ℝ)
  sub : units ⊆ 𝒰
  pos : 0 < r
  nonneg : 0 ≤ z ∧ 0 ≤ e
  apart ⦃p : P⦄ : 0 < e p → z p = 0
  unit ⦃f : ℂ → ℝ⦄ : ContDiff ℝ ∞ f → (∀ x, f x ≠ 0 → ‖x - γ‖ ≤ r) → ∃ u ∈ units, ∃ C, ∀ p, B.Region e e' p → |u p - D p * f (b p)| ≤ C * (z p + e p)
  band : ∃ C ≥ 0, ∀ p, B.Region e e' p → -C * (z p + e p) ≤ V p ∧ (‖b p - γ‖ ≤ r → D p ≤ C * (V p + C * (z p + e p)))
  dot ⦃ε : ℝ⦄ : 0 < ε → ∀ᶠ n in atTop, ∃ C, ∀ p, B.Region e e' p → B.y n p ≤ C * ((if ‖b p - γ‖ ≤ ε then (D p : ℝ) else 0) + (z p + e p))
  graph ⦃δ : ℝ⦄ : 0 < δ → ∃ ε > 0, ∃ C, ∀ p, 0 < B.wide p → ‖b p - γ‖ ≤ ε → C * z p < D p → ‖graph p - B.β‖ ≤ δ
  legs : ∃ C, ∀ p, 0 < e p → C * e p < V p → 0 < e' p ∧ 4 * e' p ≤ 5 * e p

namespace Ball.Lens
variable {B} (L : B.Lens e e')

def pull (ρ : Q → P) : (B.pull ρ).Lens (e ∘ ρ) (e' ∘ ρ) :=
  ⟨L.γ, L.r, L.D ∘ ρ, L.b ∘ ρ, _, image_mono L.sub, L.pos,
    ⟨fun _ => L.nonneg.1 _, fun _ => L.nonneg.2 _⟩, fun _ h => L.apart h, fun _ a b => let ⟨u, m, C, h⟩ := L.unit a b; ⟨_, ⟨u, m, rfl⟩, C, (h <| ρ ·)⟩,
    L.band.imp fun _ => .imp_right (· <| ρ ·), fun _ p => (L.dot p).mono fun _ => .imp fun _ h => (h <| ρ ·), fun _ p => let ⟨ε, q, C, h⟩ := L.graph p; ⟨ε, q, C, (h <| ρ ·)⟩,
    L.legs.imp fun _ h => (h <| ρ ·)⟩

include L

theorem alone : ∀ᶠ n in atTop, ∃ M, ∀ p, 0 < e p → M * e p < V p → B.y n p ≤ M * V p := (L.dot L.pos).mono fun n ⟨a, dot⟩ => by
  obtain ⟨⟨c, c0, band⟩, k, legs⟩ := And.intro L.band L.legs
  obtain ⟨M, one, first, second⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop k).and (eventually_ge_atTop (|a| * (c * (1 + c) + 1))))).exists
  refine ⟨M, fun p pos deep => ?_⟩
  have le : e p ≤ V p := (le_mul_of_one_le_left pos.le one).trans deep.le
  have V0 := pos.trans_le le; have legs := legs p pos (lt_of_le_of_lt (by gcongr) deep)
  have mem : B.Region e e' p := .inr ⟨legs.1, by linarith⟩
  grw [dot p mem, L.apart pos, zero_add, le_abs_self a, show ite _ (L.D p : ℝ) 0 ≤ c * (V p + c * e p) by split <;> [simpa [L.apart pos] using (band p mem).2 ‹_›; positivity], le, ← second]
  linarith

theorem exists_units : ∃ u ∈ L.units, ∃ q ∈ L.units, (∃ M, ∀ p, B.Region e e' p → u p ≤ M * (V p + M * (z p + e p))) ∧
    (∀ δ > 0, ∃ (k : ℕ) (M : ℝ), ∀ p, 0 < B.wide p → M * (z p + e p) < u p - k * q p → ‖graph p - B.β‖ ≤ δ) ∧
    ∀ k : ℕ, ∃ v ∈ L.units, ∀ᶠ n in atTop, ∀ᶠ M : ℝ in atTop, ∀ p, B.Region e e' p → letI φ := M * (z p + e p);
      -φ ≤ v p ∧ min (v p) (B.y n p) ≤ φ ∧ ∀ x ∈ [u p, v p + u p - k * q p], 0 ≤ x + φ ∧ B.y n p ≤ M * (x + φ) := by
  have φ0 p : 0 ≤ z p + e p := add_nonneg (L.nonneg.1 p) (L.nonneg.2 p)
  let χ {s : ℝ} (p : 0 < s) : ContDiffBump L.γ := ⟨s / 2, s, half_pos p, half_lt_self p⟩
  have on {s} (p : 0 < s) {x} (n : χ p x ≠ 0) : ‖x - L.γ‖ ≤ s := (mem_ball_iff_norm.1 ((χ p).support_eq.subset n)).le
  have one {s} (p : 0 < s) {x} (l : ‖x - L.γ‖ ≤ s / 2) : χ p x = 1 := (χ p).one_of_mem_closedBall (mem_closedBall_iff_norm.2 l)
  have smooth : ContDiff ℝ ∞ (‖· - L.γ‖ ^ 2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  obtain ⟨u, mu, a, first⟩ := L.unit (χ L.pos).contDiff fun _ => on L.pos
  obtain ⟨q, mq, b, second⟩ := L.unit ((χ L.pos).contDiff.mul smooth) fun _ n => on L.pos (left_ne_zero_of_mul n)
  refine ⟨u, mu, q, mq, ?_, fun δ δ0 => ?_, fun k => ?_⟩
  · obtain ⟨c, c0, band⟩ := L.band
    refine ⟨c + (|a| + 1), fun p m => ?_⟩
    have := φ0 p; obtain ⟨W, W0, eW⟩ : ∃ W ≥ 0, V p = W - c * (z p + e p) := ⟨V p + c * (z p + e p), by linarith [(band p m).1], by ring⟩
    have le : L.D p * χ L.pos (L.b p) ≤ c * W := (eq_or_ne (χ L.pos (L.b p)) 0).elim (fun e => by rw [e, mul_zero]; positivity) fun n =>
      (mul_le_of_le_one_right (L.D p).coe_nonneg (χ L.pos).le_one).trans (by simpa [eW] using (band p m).2 (on L.pos n))
    grw [sub_le_iff_le_add.1 (le_of_abs_le (first p m)), le, le_abs_self a, eW, ← sub_nonneg]; ring_nf; have := L.nonneg.1 p; have := L.nonneg.2 p; dsimp at *; positivity
  · obtain ⟨ε, ε0, c, near⟩ := L.graph δ0
    obtain ⟨k, big⟩ := exists_lt_nsmul (pow_pos ε0 2) 1
    refine ⟨k, a + k * b + |c|, fun p m deep => ?_⟩
    replace deep : |c| * (z p + e p) < L.D p * χ L.pos (L.b p) * (1 - k * ‖L.b p - L.γ‖ ^ 2) := by
      linarith [(abs_le.1 (first p (.inl m))).2, mul_le_mul_of_nonneg_left (abs_le.1 (second p (.inl m))).1 k.cast_nonneg]
    have D0 := mul_nonneg (L.D p).coe_nonneg ((χ L.pos).nonneg' (L.b p))
    refine near p m (le_of_sq_le_sq (lt_of_mul_lt_mul_left (a := (k : ℝ)) ?_ k.cast_nonneg).le ε0.le) (lt_of_le_of_lt ?_ (deep.trans_le
      ((mul_le_of_le_one_right D0 (sub_le_self _ (by positivity))).trans (mul_le_of_le_one_right (L.D p).coe_nonneg (χ L.pos).le_one))))
    · linarith [pos_of_mul_pos_right (deep.trans_le' (mul_nonneg (abs_nonneg c) (φ0 p))) D0, nsmul_eq_mul k (ε ^ 2)]
    exact mul_le_mul (le_abs_self c) (le_add_of_nonneg_right (L.nonneg.2 p)) (L.nonneg.1 p) (abs_nonneg c)
  obtain ⟨s, ⟨less, small⟩, s0 : 0 < s⟩ := ((((eventually_le_nhds L.pos).and (((by fun_prop : Continuous fun s : ℝ => k * s ^ 2).tendsto' 0 0 (by simp)).eventually_le_const
    one_pos)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨v, mv, c, third⟩ := L.unit (f := fun x => χ L.pos x * (k * ‖x - L.γ‖ ^ 2 * (1 - χ s0 x)))
    ((χ L.pos).contDiff.mul ((contDiff_const.mul smooth).mul (contDiff_const.sub (χ s0).contDiff))) fun _ n => on L.pos (left_ne_zero_of_mul n)
  refine ⟨v, mv, (L.dot (half_pos s0)).mono fun n ⟨d, dot⟩ => ?_⟩
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop (2 * d), eventually_ge_atTop 0, eventually_ge_atTop (a + 1), eventually_ge_atTop (c + a + k * b + 1)] with M lc ld M0 la lb p m
  have φ0 := φ0 p; have x0 := (χ L.pos).nonneg' (L.b p); have y0 := sub_nonneg.2 ((χ s0).le_one (x := L.b p))
  replace dot := (dot p m).trans (mul_le_mul_of_nonneg_right (show d ≤ M / 2 by linarith) (by positivity))
  have ⟨v₁, v₂⟩ := abs_le.1 ((third p m).trans (mul_le_mul_of_nonneg_right lc φ0))
  have key {x f} (l : L.D p * f + (z p + e p) ≤ x) (f0 : 0 ≤ f) (f1 : ‖L.b p - L.γ‖ ≤ s / 2 → 1 ≤ 2 * f) : 0 ≤ x ∧ B.y n p ≤ M * x :=
    ⟨le_trans (by positivity) l, dot.trans ((mul_comm_div ..).trans_le <| mul_le_mul_of_nonneg_left (by
      split <;> [linarith [le_mul_of_one_le_right (L.D p).coe_nonneg (f1 ‹_›)]; linarith [mul_nonneg (L.D p).coe_nonneg f0]]) M0)⟩
  refine ⟨by linarith [(by positivity : 0 ≤ L.D p * (χ L.pos (L.b p) * (k * ‖L.b p - L.γ‖ ^ 2 * (1 - χ s0 (L.b p)))))], ?_, List.forall_mem_cons.2
    ⟨key (by linarith [(abs_le.1 (first p m)).1, mul_le_mul_of_nonneg_right la φ0]) x0 fun l => by simp [one L.pos (l.trans (by gcongr))], List.forall_mem_singleton.2
      (key (f := χ L.pos (L.b p) * (1 - k * ‖L.b p - L.γ‖ ^ 2 * χ s0 (L.b p))) ?_ (mul_nonneg x0 (sub_nonneg.2 ?_)) fun l => ?_)⟩⟩
  · split at dot; exacts [min_le_of_left_le (by simpa [one s0 ‹_›] using v₂), min_le_of_right_le (by linarith [mul_nonneg M0 φ0])]
  · linarith [(abs_le.1 (first p m)).1, (abs_le.1 (third p m)).1, mul_le_mul_of_nonneg_left (abs_le.1 (second p m)).2 k.cast_nonneg, mul_le_mul_of_nonneg_right lb φ0]
  · obtain e | n := eq_or_ne (χ s0 (L.b p)) 0 <;> [simp [e]; grw [(χ s0).le_one, on s0 n, mul_one, small]]
  grw [one L.pos (l.trans (by gcongr)), one s0 l, l]; linarith

end Ball.Lens
end FormsAsCovers.Summit.Far.Scales

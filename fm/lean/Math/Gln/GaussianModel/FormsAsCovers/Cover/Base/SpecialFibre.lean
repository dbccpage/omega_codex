import Gln.GaussianModel.FormsAsCovers.Period.CountableProfiles
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section

namespace FormsAsCovers.Cover.GraphMeasures
open GaussianFoundations FormsAsCovers.Period Real Filter

variable {Y : Flow} {K r ε M t : ℝ} {W W' : ℝ → ℝ} {𝓕 : Set (Y → ℝ)} {ψ : Y → ℝ}

structure Late (K : ℝ) (W : ℝ → ℝ) : Prop where
  continuous : Continuous W
  nonneg (t : ℝ) : 0 ≤ W t
  zero : ∀ᶠ t in atTop, W t = 0
  le : ∃ M, ∀ t, W t ≤ M * exp (K * t)

theorem Late.add (a : Late K W) (b : Late K W') : Late K (W + W') := ⟨a.1.add b.1, fun t => add_nonneg (a.2 t) (b.2 t), (a.3.and b.3).mono fun _ z => by simp [z],
  let ⟨M, x⟩ := a.4; let ⟨M', y⟩ := b.4; ⟨M + M', fun t => by grw [Pi.add_apply, x, y, add_mul]⟩⟩

theorem Late.mul (a : Late K W) (c : Continuous W') (p : ∀ t, 0 ≤ W' t) (l : ∀ t, W' t ≤ M) : Late K fun t => W' t * W t :=
  ⟨c.mul a.1, fun t => mul_nonneg (p t) (a.2 t), a.3.mono fun _ z => by simp [z],
    let ⟨C, x⟩ := a.4; ⟨M * C, fun t => (mul_le_mul (l t) (x t) (a.2 t) ((p t).trans (l t))).trans_eq (mul_assoc ..).symm⟩⟩

theorem Late.of_compact (c : Continuous W) (p : ∀ t, 0 ≤ W t) (k : HasCompactSupport W) : Late K W :=
  ⟨c, p, atTop_le_cocompact (coclosedCompact_eq_cocompact (X := ℝ) ▸ hasCompactSupport_iff_eventuallyEq.1 k),
    ((k.mul_right (f' := fun t => (exp (K * t))⁻¹)).exists_bound_of_continuous (c.mul (by fun_prop (disch := simp)))).imp
      fun _ l t => (mul_inv_le_iff₀ (exp_pos _)).1 (le_of_abs_le (l t))⟩

theorem Late.mono (a : Late K W) (l : r ≤ K) : Late r W := ⟨a.1, a.2, a.3, by
  obtain ⟨⟨s, z⟩, M, x⟩ := And.intro (eventually_atTop.1 a.3) a.4
  refine ⟨|M| * exp ((K - r) * s), fun t => (le_total s t).elim (fun k => by rw [z t k]; positivity) fun k => (x t).trans ?_⟩
  rw [mul_assoc, ← exp_add]; gcongr; exacts [le_abs_self M, by nlinarith]⟩

def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

theorem bump_eq_zero (l : 2 ≤ |t|) : bump t = 0 := bump.zero_of_le_dist (by simpa [bump])

theorem bump_le {x : ℝ} (h : |t| ≤ 2 → 0 ≤ x) : bump t ≤ exp x :=
  (le_total |t| 2).elim (fun l => bump.le_one.trans (one_le_exp (h l))) fun l => (bump_eq_zero l).trans_le (exp_pos _).le

def IsWedge (K : ℝ) (W : ℝ → ℝ) : Prop := ∃ (r M : ℝ) (a : ℕ → ℝ), (∀ j, 0 ≤ a j ∧ a j ≤ M * exp (-(K + 1) * j)) ∧ ∀ t, HasSum (fun j => a j * bump (t + (j - r))) (W t)

theorem IsWedge.late (p : 0 ≤ K) : IsWedge K W → Late K W := fun ⟨r, M, a, l, s⟩ => by
  have M0 : 0 ≤ M := by simpa using (l 0).1.trans (l 0).2
  have pos (j t) := mul_nonneg (l j).1 (bump.nonneg' t)
  refine ⟨(continuous_tsum (f := fun j t => a j * bump (t + (j - r))) (fun _ => by have := bump.continuous; fun_prop) (summable_exp_neg_nat.mul_left M) fun j t => ?_).congr
    (s · |>.tsum_eq), fun t => (s t).nonneg (pos · _), (eventually_ge_atTop (r + 2)).mono fun t k => (s t).unique (hasSum_zero.congr_fun fun j => ?_),
    (∑' j : ℕ, exp (-j)) * (M * exp (K * (2 - r))), fun t => hasSum_le (fun j => ?_) (s t) ((summable_exp_neg_nat.hasSum.mul_right _).mul_right _)⟩
  · grw [norm_of_nonneg (pos ..), mul_le_of_le_one_right (l j).1 bump.le_one, (l j).2]; gcongr; nlinarith [j.cast_nonneg (α := ℝ)]
  · rw [bump_eq_zero (le_abs.2 (.inl (by linarith [j.cast_nonneg (α := ℝ)]))), mul_zero]
  refine (mul_le_mul (l j).2 (bump_le (x := K * (t + (j - r) + 2)) fun k => mul_nonneg p (by linarith [abs_le.1 k])) bump.nonneg (by positivity)).trans_eq ?_
  rw [mul_left_comm _ M]; simp only [mul_assoc M, ← exp_add]; ring_nf

def thetaProfileError (K r ε M t : ℝ) : ℝ := if t ≤ r then min (ε * exp (t / 4)) (M * exp (K * t)) else 0

theorem exists_wedge (p : 0 ≤ K) (r) {δ : ℝ} (d : 0 < δ) : ∃ ε > 0, ∀ M > 0, ∃ W, IsWedge K W ∧ (∀ t ≥ r + 2, W t = 0) ∧
    ∀ t, thetaProfileError (K + 1) r ε M t ≤ W t ∧ W t ≤ δ * exp (-|t| / 8) := by
  have geo {b : ℝ} (p : 0 < b) : Summable fun j : ℕ => exp (j * -b) := summable_exp_nat_mul_iff.2 (by simpa)
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt d ((∑' j : ℕ, exp (j * -(1 / 8))) * exp (|r| + 1))
  refine ⟨ε, e, fun M m => ?_⟩
  let a (j : ℕ) := min (ε * exp ((r - j) / 4)) (M * exp ((K + 1) * (r - j)))
  have pos (j t) : 0 ≤ a j * bump t := mul_nonneg (by positivity) bump.nonneg
  have le (t) (j : ℕ) : a j * bump (t + (j - r)) ≤ exp (j * -(1 / 8)) * exp (|r| + 1) * ε * exp (-|t| / 8) := by
    refine (mul_le_mul (min_le_left ..) (bump_le (x := j / 8 - r / 4 + |r| + 1 - |t| / 8) fun k => ?_) bump.nonneg (by positivity)).trans_eq ?_
    · have := j.cast_nonneg (α := ℝ); clear * - k this; grind only [abs, max_def]
    rw [mul_comm _ ε]; simp only [mul_assoc ε, ← exp_add]; ring_nf
  have big (t : ℝ) := (((geo (b := 1 / 8) (by simp)).hasSum.mul_right (exp (|r| + 1))).mul_right ε).mul_right (exp (-|t| / 8))
  have sum (t) := (big t).summable.of_nonneg_of_le (pos · _) (le t)
  refine ⟨_, ⟨r, M * exp ((K + 1) * r), a, fun j => ⟨by positivity, min_le_of_right_le (by rw [mul_assoc, ← exp_add]; ring_nf; rfl)⟩, (sum · |>.hasSum)⟩,
    fun t l => (tsum_congr fun j => mul_eq_zero_of_right _ (bump_eq_zero (le_abs.2 (.inl (by linarith [j.cast_nonneg (α := ℝ)]))))).trans tsum_zero,
    fun t => ⟨?_, (hasSum_le (le t) (sum t).hasSum (big t)).trans (by gcongr)⟩⟩
  unfold thetaProfileError; split_ifs with k; swap; exact tsum_nonneg (pos · _)
  have lo := Nat.floor_le (sub_nonneg.2 k); have hi := Nat.lt_floor_add_one (r - t)
  refine le_trans ?_ ((sum t).le_tsum ⌊r - t⌋₊ fun j _ => pos j _)
  rw [bump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (show |_| ≤ (1 : ℝ) from abs_le.2 ⟨by linarith, by linarith⟩)), mul_one]
  unfold a; gcongr <;> linarith

structure Approximates (𝓕 : Set (Y → ℝ)) : Prop where
  continuous {θ} : θ ∈ 𝓕 → Continuous θ
  near {ψ : Y → ℝ} : Profile ψ → ∀ᶠ r in atTop, ∀ K ≥ 3, ∀ ε > 0, ∃ θ ∈ 𝓕, ∃ M > 0, ∀ y, |θ y - ψ y| ≤ thetaProfileError K r ε M (Y.pos y)

theorem eventually_pos_lt (k : HasCompactSupport ψ) : ∀ᶠ r in atTop, ∀ y ∈ tsupport ψ, |Y.pos y| < r :=
  let ⟨s, l⟩ := k.exists_bound_of_continuousOn Y.continuous_pos.continuousOn; (eventually_gt_atTop s).mono fun _ k y m => (l y m).trans_lt k

theorem Approximates.exists_wedge (h : Approximates 𝓕) (p : 2 ≤ K) (a : Profile ψ) {δ : ℝ} (d : 0 < δ) : ∃ θ ∈ 𝓕, ∃ W, IsWedge K W ∧
    (∀ t, W t ≤ δ * exp (-|t| / 8)) ∧ (∀ y, |θ y - ψ y| ≤ W (Y.pos y)) ∧ ∀ y ∈ tsupport ψ, 0 < W (Y.pos y) := by
  obtain ⟨r, near, lt⟩ := ((h.near a).and (eventually_pos_lt a.compact)).exists
  obtain ⟨ε, e, k⟩ := GraphMeasures.exists_wedge (zero_le_two.trans p) r d
  obtain ⟨θ, m, M, M0, le⟩ := near (K + 1) (by linarith) ε e
  obtain ⟨W, w, -, l⟩ := k M M0
  refine ⟨θ, m, W, w, (l · |>.2), fun y => (le y).trans (l _).1, fun y m => (l _).1.trans_lt' ?_⟩
  rw [thetaProfileError, ite_eq_left (lt_of_abs_lt (lt y m)).le]; positivity

variable (Y) in
theorem exists_dense : ∃ χ : ℕ → Y → ℝ, (∀ i, Profile (χ i)) ∧ ∀ {ψ}, Profile ψ → ∀ δ > 0, ∃ i, ∀ y, χ i y ≤ ψ y ∧ ψ y ≤ χ i y + δ := by
  obtain ⟨𝒯, -, -, few, s⟩ := IsDenseProfileMonoid.exists_countable (𝒯 := ⟨⟨{ψ : Y → ℝ | Profile ψ}, Profile.add⟩, Profile.zero⟩) ⟨id, fun {φ ψ} a b l =>
    ⟨ψ, b, fun y => (em (y ∈ tsupport φ)).elim (l y · |>.le) fun m => (image_eq_zero_of_notMem_tsupport m).trans_le (b.1 y), le_rfl⟩⟩
    Set.countable_empty (Set.empty_subset _)
  obtain ⟨χ, onto⟩ := exists_surjective_nat 𝒯
  exact ⟨(χ ·), fun i => s.profile (χ i).2, fun a δ d => let ⟨φ, m, u⟩ := s.exists_under a d; (onto ⟨φ, m⟩).imp fun i e => by dsimp only; rw [e]; exact u⟩

variable (K 𝓕) in
structure Supplies (𝒯 : AddSubmonoid (Y → ℝ)) (slack : ℕ → ℝ → ℝ) : Prop extends IsDenseProfileMonoid 𝒯 where
  countable : Countable 𝒯
  le : 𝒯 ≤ .closure {ψ | Profile ψ ∧ ∃ θ ∈ 𝓕, ∃ W, IsWedge K W ∧ ψ = (θ - W ∘ Y.pos)⁺ ∧ Continuous θ ∧ ∃ χ, Profile χ ∧ ∀ y, |θ y - χ y| ≤ W (Y.pos y)}
  mem (n) : slack n ∈ AddSubmonoid.closure {W | IsWedge K W}
  small (n t) : slack n t ≤ 1 / (n + 1) * exp (-|t| / 8)
  near {ψ : Y → ℝ} : ψ ∈ 𝒯 → ∀ᶠ n in atTop, (∃ θ ∈ 𝓕, ∀ y, |θ y - ψ y| ≤ slack n (Y.pos y)) ∧ ∀ y ∈ tsupport ψ, 0 < slack n (Y.pos y)

theorem Approximates.exists_supplies (h : Approximates 𝓕) (p : 2 ≤ K) : ∃ 𝒯 slack, Supplies K 𝓕 𝒯 slack := by
  have p' := zero_le_two.trans p
  obtain ⟨χ, prof, dense⟩ := exists_dense Y
  choose θ mem W wedge small near _ using fun i : ℕ × ℕ => h.exists_wedge p (prof i.1) (Nat.one_div_pos_of_nat (n := i.2))
  let g (i) := (θ i - W i ∘ Y.pos)⁺
  have le (i y) : g i y ≤ χ i.1 y := sup_le (sub_le_comm.1 (le_of_abs_le (near i y))) ((prof _).1 y)
  have profile (i) : Profile (g i) := ⟨fun _ => le_sup_right, ((h.1 (mem i)).sub (((wedge i).late p').1.comp Y.continuous_pos)).sup continuous_const,
    (prof i.1).3.mono fun y n z => n (le_antisymm ((le i y).trans z.le) le_sup_right)⟩
  have all {ψ} (m : ψ ∈ AddSubmonoid.closure (Set.range g)) : Profile ψ :=
    AddSubmonoid.closure_induction (Set.forall_mem_range.2 profile) .zero (fun _ _ _ _ => .add) m
  have few : Countable (AddSubmonoid.closure (Set.range g)) := by
    rw [← Submodule.span_nat_eq_addSubmonoidClosure]; exact inferInstanceAs (Countable (Submodule.span ℕ (Set.range g)))
  obtain ⟨ψ, onto⟩ := exists_surjective_nat (AddSubmonoid.closure (Set.range g))
  choose θ' mem' V wedge' small' near' pos using fun n i : ℕ => h.exists_wedge p (all (ψ i).2) (δ := 1 / (n + 1) / (n + 1)) (by positivity)
  refine ⟨_, fun n => ∑ i ∈ .range (n + 1), V n i, ⟨all, fun {φ ψ} a b l => ?_⟩, few, AddSubmonoid.closure_mono (Set.range_subset_iff.2 fun i =>
    ⟨profile i, _, mem i, _, wedge i, rfl, h.1 (mem i), _, prof _, near i⟩), fun n => sum_mem fun i _ => AddSubmonoid.subset_closure (wedge' n i), fun n t => ?_, fun {φ} m => ?_⟩
  · obtain ⟨η, e, gap⟩ := a.3.exists_forall_le' (b.2.sub a.2).continuousOn (a := 0) fun y m => sub_pos.2 (l y m)
    obtain ⟨⟨i, k⟩, j, d⟩ := And.intro (dense b (η / 3) (by positivity)) (exists_nat_one_div_lt (by positivity : 0 < η / 3))
    refine ⟨g (i, j), AddSubmonoid.subset_closure ⟨_, rfl⟩, fun y => ?_, fun y => (le _ y).trans (k y).1⟩
    by_cases m : y ∈ tsupport φ
    swap; exact le_sup_of_le_right (image_eq_zero_of_notMem_tsupport m).le
    have := (small (i, j) (Y.pos y)).trans (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (by linarith [abs_nonneg (Y.pos y)])))
    exact le_sup_of_le_left (show _ ≤ θ _ y - W _ (Y.pos y) by linarith [abs_le.1 (near (i, j) y), k y, show η ≤ ψ y - φ y from gap y m])
  · grw [Finset.sum_apply, Finset.sum_le_card_nsmul _ _ _ fun i _ => small' n i t]; simp; field_simp; rfl
  obtain ⟨i, e⟩ := onto ⟨φ, m⟩
  obtain rfl := congrArg Subtype.val e
  refine (eventually_ge_atTop i).mono fun n l => ?_
  have k (t) : V n i t ≤ (∑ i ∈ .range (n + 1), V n i) t :=
    Finset.single_le_sum (f := V n) (fun j _ => ((wedge' n j).late p').2) (Finset.mem_range_succ_iff.2 l) t
  exact ⟨⟨_, mem' n i, fun y => (near' n i y).trans (k _)⟩, fun y m => (pos n i y m).trans_le (k _)⟩

end FormsAsCovers.Cover.GraphMeasures

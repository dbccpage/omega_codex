import Gln.GaussianModel.AllRanks.Ample.Defs
noncomputable section
namespace Grand.Ample
open Tube Entry Matrix
variable {n j : ℕ} {N : Window} {r ℓ : ℝ} {B : AtomicBall n N}

namespace Inner
variable (f : FramedBall n N j) {a b : f.Atom}

def len (a : f.Atom) : ℝ := f.quad (f.coord a) + ‖(f.addr a).1‖ ^ 2

def gram : Matrix (Fin j) (Fin j) ℝ := f.q + f.gᵀ * f.g

theorem quad_gram_eq (t) : quad (gram f) t = quad f.q t + (f.g *ᵥ t) ⬝ᵥ (f.g *ᵥ t) := by rw [gram, quad_add, quad_gram]

theorem len_eq (a) : len f a = quad (gram f) (f.coord a) := (BallForms.form_add_gram ..).symm

theorem len_nonneg (a) : 0 ≤ len f a := add_nonneg (f.zero_le_quad _) (sq_nonneg _)

theorem one_le_den (N : Window) : (1 : ℝ) ≤ N.den := Nat.one_le_cast.2 (NeZero.pos N.den)

theorem one_le_size (N : Window) : (1 : ℝ) ≤ N.size := Nat.one_le_cast.2 (NeZero.pos N.size)

theorem den_mul_len (a) : N.den ^ 2 * len f a = quad (gram f) (pt a.1) := by
  have := one_le_den N
  rw [len_eq, FramedBall.coord_eq_smul, quad_smul_vec]; field_simp; rfl

theorem len_le (a) : len f a ≤ quad (gram f) (pt a.1) := den_mul_len f a ▸ le_mul_of_one_le_left (len_nonneg f a) (one_le_pow₀ (one_le_den N))

theorem len_eq_zero : len f a = 0 ↔ a.1 = 0 := by
  refine ⟨fun h => of_not_not fun k => (quad_pos f.posDef (pt_eq_zero.not.2 k)).ne ((den_mul_len f a).symm.trans (by simp [h])).symm, fun h => ?_⟩
  exact le_antisymm (by simpa [h] using len_le f a) (len_nonneg f a)

@[simp] theorem len_zero : len f 0 = 0 := (len_eq_zero f).2 rfl

theorem len_smul (k : ℕ) (a) : len f (k • a) = k ^ 2 * len f a := by rw [len_eq, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, quad_smul_vec, len_eq]

theorem len_sub_le (a b) : len f (a - b) ≤ 2 * len f a + 2 * len f b := by
  simp only [len_eq, map_sub]; exact quad_sub_le f.posDef.posSemidef ..

theorem len_add_le (a b) : len f (a + b) ≤ 2 * len f a + 2 * len f b := by
  have : len f (-b) = len f b := by simp only [len_eq, map_neg, quad, mulVec_neg, neg_dotProduct_neg]
  simpa only [sub_neg_eq_add, this] using len_sub_le f a (-b)

theorem finite_len (ℓ) : {a | len f a ≤ ℓ}.Finite := by
  obtain ⟨C, p, h⟩ := f.exists_sq_le
  refine ((isCompact_closedBall (0 : Fin j → ℤ) (√(C * ℓ) * N.den)).finite_of_discrete.prod (Set.toFinite .univ)).subset fun a l => ⟨?_, trivial⟩
  refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (div_le_iff₀ (by linarith [one_le_den N])).1 ?_)
  simpa [Int.norm_eq_abs] using (norm_le_pi_norm _ k).trans (Real.le_sqrt_of_sq_le ((h (f.coord a)).trans (mul_le_mul_of_nonneg_left l p.le)))

theorem moderate_ball (hr : 0 < r) : Moderate r f.ball ↔ f.q'.trace ≤ r ^ 2 ∧ ∀ a, len f a ≠ 0 → 1 ≤ r ^ 2 * len f a := by
  have e (x) : r⁻¹ ≤ √x ↔ 1 ≤ r ^ 2 * x := by rw [Real.le_sqrt' (by positivity), inv_pow, inv_le_iff_one_le_mul₀' (by positivity)]
  refine ⟨fun h => ⟨(Real.sqrt_le_left hr.le).1 h.1, fun a k => (e _).1 (h.2 f rfl a ((len_eq_zero f).not.1 k))⟩,
    fun h => ⟨(Real.sqrt_le_left hr.le).2 h.1, fun g k a ne => (e _).2 ?_⟩⟩
  obtain ⟨-, i, hi⟩ := FramedBall.ball_eq_iff.1 k.symm
  have : len f (i a) = len g a := by rw [len, (hi a).1, (hi a).2]; rfl
  exact (h.2 (i a) (this ▸ (len_eq_zero g).not.2 ne)).trans_eq (congrArg _ this)

theorem moderate_mono {r'} (h : Moderate r B) (p : 0 < r) (l : r ≤ r') : Moderate r' B :=
  ⟨h.1.trans l, fun f e a k => (inv_anti₀ p l).trans (h.2 f e a k)⟩

theorem exists_frame_zero : ∃ f : FramedBall n N 0, f.ball = 0 ∧ f.q' = 0 ∧ ∀ a : f.Atom, a = 0 :=
  ⟨_, rfl, rfl, fun a => Prod.ext (Subsingleton.elim ..) (Subtype.ext a.2.2)⟩

theorem theta_zero (F) : (0 : AtomicBall n N).theta F = F 0 0 := by
  obtain ⟨f, e, -, h⟩ := exists_frame_zero (n := n) (N := N)
  rw [← e, AtomicBall.theta_ball, tsum_eq_single 0 fun a k => absurd (h a) k]; simp [BallForms.quad]

@[simp] theorem q'_zero : (0 : AtomicBall n N).q' = 0 := rfl

theorem moderate_zero (hr : 0 < r) : Moderate r (0 : AtomicBall n N) := by
  obtain ⟨f, e, q, h⟩ := exists_frame_zero (n := n) (N := N)
  exact e ▸ (moderate_ball f hr).2 ⟨by simp [q, sq_nonneg], fun a k => absurd (by rw [h a, len_zero]) k⟩

theorem quad_le_trace {q : Matrix (Fin n) (Fin n) ℝ} (h : q.PosSemidef) (t) : quad q t ≤ q.trace * (t ⬝ᵥ t) := by
  obtain ⟨g, rfl⟩ := exists_gram h
  rw [quad_gram, trace_mul_comm, trace, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => (sq _).ge.trans (dot_sq_le_dot (g k) t)

theorem blurLE_of_moderate (h : Moderate r B) : B.BlurLE (r ^ 2) := fun t => by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  exact (quad_le_trace f.q'_nonneg t).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.1 h.1).2 (dot_nonneg t))

theorem gram_le_Q (h : Moderate r f.ball) (t) : quad (gram f) t ≤ (1 + r ^ 2) * quad f.Q t :=
  (quad_gram_eq f t).trans_le (length_le_form f.g f.q_nonneg f.q'_nonneg (sq_nonneg r) (blurLE_of_moderate h) t)

theorem Q_le_gram (t) : quad f.Q t ≤ quad (gram f) t := (form_le_length f.g f.q f.q'_nonneg t).trans (quad_gram_eq f t).ge

theorem spaced_of_moderate (hr : 0 < r) (h : Moderate r B) : B.Spaced (r ^ 2 * (1 + r ^ 2)) := by
  rintro j f rfl t ne
  grw [mul_assoc, ← gram_le_Q f h, ← len_le f (t, 0)]
  exact ((moderate_ball f hr).1 h).2 _ ((len_eq_zero f).not.2 ne)

theorem moderate_of_spaced {R} (hr : 0 < r) (p : 0 ≤ R) (h : B.Spaced R) (k : B.q'.trace ≤ r ^ 2) (l : R * N.den ^ 2 ≤ r ^ 2) : Moderate r B := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  refine (moderate_ball f hr).2 ⟨k, fun a ne => ?_⟩
  have := len_nonneg f a
  grw [← l, mul_assoc, den_mul_len, ← Q_le_gram]
  exact h j f rfl _ ((len_eq_zero f).not.1 ne)

theorem annulus_nonneg (s) : 0 ≤ annulus s := mul_nonneg (hat_nonneg _) (sub_nonneg.2 (hat_le _))

theorem annulus_eq_zero {s} (h : 1 ≤ s) : annulus s = 0 := by rw [annulus, hat_eq_zero (by linarith), zero_mul]

theorem cut_eq (hr : 0 < r) (B : AtomicBall n N) : cut r B = hat (B.q'.trace / r ^ 2) * hat (2 * B.theta fun x b => annulus (r ^ 2 * (b + ‖x.1‖ ^ 2))) := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  classical
  refine ite_eq_left_iff.2 fun h => Eq.symm (of_not_not fun k => h ((moderate_ball f (by positivity)).2 ⟨?_, fun a ne => le_of_not_gt fun l => ?_⟩))
  · exact le_of_not_gt fun l => left_ne_zero_of_mul k (hat_eq_zero ((le_div_iff₀ (by positivity)).2 (le_trans (by nlinarith) l.le)))
  have p : 0 < √(r ^ 2 * len f a) := by have := (len_nonneg f a).lt_of_ne' ne; positivity
  have e := Real.sq_sqrt (Real.sqrt_pos.1 p).le
  generalize √(r ^ 2 * len f a) = s at p e
  obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, 1 / 4 ≤ m * s ∧ m * s ≤ 1 / 2 := ⟨⌊1 / 2 / s⌋₊, (div_le_iff₀ p).1 (le_of_eq_of_le (by ring)
    (Nat.div_two_lt_floor (a := 1 / 2 / s) ((one_le_div p).2 (by nlinarith))).le), (le_div_iff₀ p).1 (Nat.floor_le (by positivity))⟩
  refine right_ne_zero_of_mul k (hat_eq_zero (le_mul_of_one_le_right zero_le_two (le_trans ?_
    (Summable.le_tsum (f := fun a => annulus (r ^ 2 * len f a)) (summable_of_hasFiniteSupport ((finite_len f (1 / r ^ 2)).subset fun a k => ?_)) (m • a) fun _ _ => annulus_nonneg _))))
  · rw [len_smul, mul_left_comm, ← e, ← mul_pow, annulus, hat_eq_one (by positivity) (by nlinarith), hat_eq_zero (by nlinarith)]; simp
  · exact (le_div_iff₀' (by positivity)).2 (le_of_not_ge fun l => k (annulus_eq_zero l))
end Inner
open Inner

theorem cut_nonneg (r) (B : AtomicBall n N) : 0 ≤ cut r B := by
  unfold cut; split_ifs; exacts [mul_nonneg (hat_nonneg _) (hat_nonneg _), le_rfl]

theorem cut_le_one (r) (B : AtomicBall n N) : cut r B ≤ 1 := by
  unfold cut; split_ifs; exacts [(mul_le_of_le_one_left (hat_nonneg _) (hat_le _)).trans (hat_le _), zero_le_one]

theorem cut_eq_one (hr : 0 < r) (h : Moderate r B) : cut r B = 1 := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  obtain ⟨h, k⟩ := (moderate_ball f hr).1 h
  have e : f.ball.theta (fun x b => annulus (r ^ 2 * (b + ‖x.1‖ ^ 2))) = 0 := (tsum_congr (f := fun a => annulus (r ^ 2 * len f a)) fun a =>
    (em (len f a = 0)).elim (fun e => by simp [e, annulus]) fun e => annulus_eq_zero (k a e)).trans tsum_zero
  rw [cut_eq hr, e, AtomicBall.q'_ball, hat_eq_one (div_nonneg f.q'_nonneg.trace_nonneg (sq_nonneg r)) (div_le_one_of_le₀ h (sq_nonneg r))]; simp

theorem cut_zero (hr : 0 < r) : cut r (0 : AtomicBall n N) = 1 := cut_eq_one hr (moderate_zero hr)

theorem moderate_of_cut (h : cut r B ≠ 0) : Moderate (2 * r) B := of_not_not fun k => h (ite_eq_right k)

theorem Inner.measurable_theta {F : ℝ → N.Point n → ℝ → ℝ} (h : ∀ x, ∀ b ≥ 0, Measurable fun a => F a x (Real.exp (-2 * a) * b)) (B : AtomicBall n N) :
    Measurable fun a => (B.move a).theta (F a) := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  have e (a) : (f.ball.move a).theta (F a) = ∑' t : f.Atom, F a (f.addr t) (Real.exp (-2 * a) * f.quad (f.coord t)) := by
    rw [AtomicBall.move_ball]; exact tsum_congr fun t => congrArg _ (quad_smul ..)
  simp only [e]
  exact .tsum fun t => h _ _ (f.zero_le_quad _)

theorem measurable_cut (hr : 0 < r) (B : AtomicBall n N) : Measurable fun a => cut r (B.move a) := by
  simp only [cut_eq hr]
  refine .mul ?_ (continuous_hat.measurable.comp ((measurable_theta (fun x _ _ => by unfold annulus; fun_prop) B).const_mul 2))
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  simp only [AtomicBall.move_ball, AtomicBall.q'_ball, FramedBall.move, BallForms.flow, trace_smul]; fun_prop

theorem measurable_ball {F : AtomicBall n N → ℝ} (h : ∀ B : AtomicBall n N, Measurable fun a => F (B.move a)) (c : Chain n) :
    Measurable ((c.times N.mod).indicator fun t => F (c.ball N t)) := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  swap
  · rw [c.times_of_z_pos _ s, Set.indicator_univ, funext fun t => congrArg F (ball_eq_move s N 0 t)]
    exact (h _).comp (f := fun t => (t - 0) / c.z) (by fun_prop)
  have K {t} (m : t ∈ c.times N.mod) : (c.atoms N t : Set (N.Point n)).Countable ∧ (c.atoms N t).FG := by
    obtain ⟨j, f, e⟩ := (c.ball N t).exists_frame
    rw [← c.points_ball N s m, ← e]
    exact ⟨Set.countable_range f.addr, (AddGroup.fg_iff_addSubgroup_fg _).1 (AddGroup.fg_range f.addr)⟩
  have C : (c.atoms N '' c.times N.mod).Countable := by
    refine ((Set.countable_setOf_finite_subset (Set.countable_iUnion fun q : {q : ℚ // ↑q ∈ c.times N.mod} => (K q.2).1)).image AddSubgroup.closure).mono ?_
    rintro _ ⟨t, m, rfl⟩
    obtain ⟨u, l, k⟩ := ((c.isOpen_times _).eventually_mem m).exists_gt
    obtain ⟨q, a, b⟩ := exists_rat_btwn l
    obtain ⟨v, e⟩ := (K m).2
    exact ⟨v, ⟨v.finite_toSet, fun x h => Set.mem_iUnion.2 ⟨⟨q, c.isLowerSet_times _ b.le k⟩, c.atoms_mono N a.le (e.le (AddSubgroup.subset_closure h))⟩⟩, e⟩
  intro U hU
  rw [Set.indicator_preimage]
  refine .union ?_ ((measurable_zero hU).diff (c.isOpen_times _).measurableSet)
  convert (MeasurableSet.biUnion (C.mono (Set.sep_subset _ fun L => F (.sharp L) ∈ U)) fun L _ =>
    ((Set.ordConnected_singleton (a := L)).preimage_mono (c.atoms_mono N)).measurableSet).inter (c.isOpen_times N.mod).measurableSet using 1
  ext t
  simpa [c.ball_of_sharp N s] using fun m _ => ⟨t, m, rfl⟩

theorem central_of_height {R : ℝ} (h : B.HeightLE R) (l : (n + N.den) * R ≤ r) : Central r B := by
  have := h.one_le
  have := one_le_den N
  have : (0 : ℝ) ≤ n * R := by positivity
  have k : R ≤ r := by nlinarith
  refine ⟨by linarith, moderate_of_spaced (by linarith) (by linarith) h.shapeLE.spaced ?_ ?_, .inl (h.shapeLE.spans.mono k)⟩
  · refine (Finset.sum_le_sum (g := fun _ => R) fun i _ => by simpa using h.blurLE (Pi.single i 1)).trans ?_
    simp; nlinarith
  · grw [← show N.den * R ≤ r by linarith, mul_pow, mul_comm]; gcongr; nlinarith
end Grand.Ample

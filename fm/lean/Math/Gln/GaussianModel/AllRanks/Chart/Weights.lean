import Gln.GaussianModel.AllRanks.Chart.Cover
import Gln.GaussianModel.AllRanks.Ample.Main

noncomputable section

namespace Grand

open Matrix Tube Set Limit Ample Filter Topology

variable {n : ℕ} {ι κ : Type} {R S : ι → ℝ} {N : ι → Window} {M M' : ℝ} {x : Coord n} {k : ι → ℤ} {a : ι → ℝ}

namespace Tube

structure HasC2Bound (M : ℝ) (f : Coord n → ℝ) (x : Coord n) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  le : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f x‖ ≤ M

namespace HasC2Bound

variable {f g : Coord n → ℝ}

theorem nonneg (h : HasC2Bound M f x) : 0 ≤ M := (norm_nonneg _).trans (h.le 2 le_rfl)

theorem mono (h : HasC2Bound M f x) (l : M ≤ M') : HasC2Bound M' f x := ⟨h.1, fun k a => (h.le k a).trans l⟩

theorem of_zero (h : f =ᶠ[𝓝 x] 0) : HasC2Bound 0 f x :=
  ⟨contDiffAt_const.congr_of_eventuallyEq h, fun k _ => by simp [(h.iteratedFDeriv ℝ k).eq_of_nhds]⟩

theorem add (h : HasC2Bound M f x) (h' : HasC2Bound M' g x) : HasC2Bound (M + M') (fun x => f x + g x) x := ⟨h.1.add h'.1, fun k l => by
  rw [fun_iteratedFDeriv_add_apply (h.1.of_le (by exact_mod_cast l)) (h'.1.of_le (by exact_mod_cast l))]
  exact norm_add_le_of_le (h.le k l) (h'.le k l)⟩

theorem mul (h : HasC2Bound M f x) (h' : HasC2Bound M' g x) : HasC2Bound (4 * M * M') (fun x => f x * g x) x := by
  refine ⟨h.1.mul h'.1, fun k l => ?_⟩
  obtain ⟨s, e, o, m⟩ := _root_.eventually_nhds_iff.1 ((h.1.eventually (by simp)).and (h'.1.eventually (by simp)))
  have := norm_iteratedFDerivWithin_mul_le (fun y m => (e y m).1.contDiffWithinAt) (fun y m => (e y m).2.contDiffWithinAt) o.uniqueDiffOn m
    (n := k) (by exact_mod_cast l)
  simp only [iteratedFDerivWithin_of_isOpen _ o m] at this
  have p := h.nonneg
  have q := h'.nonneg
  calc _ ≤ _ := this
    _ ≤ ∑ i ∈ Finset.range (k + 1), k.choose i * M * M' := by
      gcongr with i m; exacts [h.le _ (by simp at m; omega), h'.le _ (by omega)]
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      gcongr; exact_mod_cast Nat.pow_le_pow_right two_pos l

end HasC2Bound

theorem Temperate.c2 {f : ι → Coord n → ℝ} (h : Temperate R f) (b : Bounded R S) : ∃ M : ι → ℝ, Bounded R M ∧ ∀ i x, ‖x‖ ≤ S i → HasC2Bound (M i) (f i) x := by
  obtain ⟨C, hC⟩ := h.bound_le 2
  refine ⟨_, (Bounded.self.big.add b).pow C, fun i x l => ⟨(contDiff_infty.1 (h.smooth i) 2).contDiffAt, fun k e => (hC i x k e).trans ?_⟩⟩
  have := big_pos (R i)
  gcongr

theorem Box.isCompact (b : Box n) : IsCompact {x | x ∈ b} := by
  have k {f : Coord n → Matrix (Fin n) (Fin n) ℝ} (h : Continuous f) : IsClosed {x | (f x).PosSemidef} := by
    simp only [posSemidef_iff_dotProduct_mulVec, ofPred_and, ofPred_forall]
    exact (isClosed_eq h.matrix_conjTranspose h).inter (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
  convert (isCompact_closedBall b.center (radius n b.height)).inter_left ((k Coord.continuous_q).inter (k Coord.continuous_q')) using 1
  exact Set.ext fun x => and_congr ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩ mem_closedBall_iff_norm.symm

def Smooth (R : ι → ℝ) (b : ι → Box n) (F : ι → Coord n → ℝ) : Prop :=
  ∃ (f : ι → Coord n → ℝ) (M : ι → ℝ), Bounded R M ∧ ∀ i, ∀ x ∈ b i, f i x = F i x ∧ HasC2Bound (M i) (f i) x

variable {b : ι → Box n} {F G : ι → Coord n → ℝ}

theorem Temperate.smoothOn (h : Temperate R F) (hb : Bounded R fun i => (b i).height) : Smooth R b F :=
  ⟨F, (h.c2 ((Bounded.const 3).mul hb)).imp fun _ h => ⟨h.1, fun i x m => ⟨rfl, h.2 i x ((b i).norm_le m.2)⟩⟩⟩

namespace Smooth

theorem congr (h : Smooth R b F) (e : ∀ i, ∀ x ∈ b i, F i x = G i x) : Smooth R b G :=
  let ⟨f, M, a, h⟩ := h; ⟨f, M, a, fun i x m => e i x m ▸ h i x m⟩

theorem reindex (h : Smooth R b F) (e : κ → ι) {S : κ → ℝ} (l : Bounded S fun k => R (e k)) : Smooth S (fun k => b (e k)) fun k => F (e k) :=
  let ⟨_, _, a, h⟩ := h; ⟨_, _, (a.comp e).trans l, fun k => h (e k)⟩

theorem const (h : Bounded R S) : Smooth R b fun i _ => S i := ⟨fun i _ => S i, _, h.abs, fun i _ _ => ⟨rfl, contDiffAt_const, by
  rintro (_ | k) - <;> simp [iteratedFDeriv_succ_const]⟩⟩

theorem add (h : Smooth R b F) (h' : Smooth R b G) : Smooth R b fun i x => F i x + G i x :=
  let ⟨f, _, a, h⟩ := h; let ⟨g, _, a', h'⟩ := h'
  ⟨fun i x => f i x + g i x, _, a.add a', fun i x m => ⟨congrArg₂ _ (h i x m).1 (h' i x m).1, (h i x m).2.add (h' i x m).2⟩⟩

theorem mul (h : Smooth R b F) (h' : Smooth R b G) : Smooth R b fun i x => F i x * G i x :=
  let ⟨f, _, a, h⟩ := h; let ⟨g, _, a', h'⟩ := h'
  ⟨fun i x => f i x * g i x, _, ((Bounded.const 4).mul a).mul a', fun i x m => ⟨congrArg₂ _ (h i x m).1 (h' i x m).1, (h i x m).2.mul (h' i x m).2⟩⟩

theorem sub (h : Smooth R b F) (h' : Smooth R b G) : Smooth R b fun i x => F i x - G i x :=
  (h.add ((const (.const (-1))).mul h')).congr fun _ _ _ => by ring

theorem fixed {b : Box n} {F : Coord n → ℝ} (h : ∀ x ∈ b, ContDiffAt ℝ 2 F x) : Smooth R (fun _ => b) fun _ => F := by
  choose M hM using fun k : Fin 3 => b.isCompact.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ k F) fun x m =>
    ((h x m).iteratedFDeriv_right (m := 0) (by rw [zero_add]; exact_mod_cast k.is_le)).continuousAt.continuousWithinAt
  exact ⟨fun _ => F, _, .const (⨆ k, M k), fun _ x m => ⟨rfl, h x m, fun k l => (hM ⟨k, by omega⟩ x m).trans (Finite.le_ciSup M _)⟩⟩

theorem continuousOn (h : Smooth R b F) (i) : ContinuousOn (F i) {x | x ∈ b i} :=
  let ⟨f, _, _, h⟩ := h; ContinuousOn.congr (f := f i) (fun x m => (h i x m).2.1.continuousAt.continuousWithinAt) fun x m => (h i x m).1.symm

theorem onFrames (h : Smooth R b F) (hb : Bounded R fun i => (b i).height) (t : Temperate R fun i => (b i).ω) :
    ∃ (f : ι → Coord n → ℝ) (M : ι → ℝ), Bounded R M ∧ ∀ i, OnFrames (M i) (f i) ∧ ∀ x : Coord n, x.Valid → f i x = (b i).ω x * F i x := by
  obtain ⟨f, M, a, h⟩ := h
  obtain ⟨M', a', h'⟩ := t.c2 ((Bounded.const 3).mul hb)
  refine ⟨fun i x => (b i).ω x * f i x, fun i => max (4 * M' i * M i) (2 * (b i).height), by bounded, fun i => ⟨?_, fun x v => ?_⟩⟩
  · have k {x : Coord n} (v : x.Valid) : HasC2Bound (max (4 * M' i * M i) (2 * (b i).height)) (fun x => (b i).ω x * f i x) x := by
      rcases le_or_gt ‖x - (b i).center‖ (radius n (b i).height) with l | l
      · exact ((h' i x ((b i).norm_le l)).mul (h i x ⟨v, l⟩).2).mono (le_max_left ..)
      refine (HasC2Bound.of_zero ?_).mono (le_max_of_le_right (by linarith [(b i).one_le]))
      filter_upwards [((continuous_sub_right (b i).center).norm.tendsto x).eventually_const_lt l] with y l
      simp [not_not.1 (mt (b i).support l.not_ge)]
    exact ⟨fun v => (k v).1, fun v => (k v).2, fun v z => (Box.heightLE ((b i).mem_of_ne v (left_ne_zero_of_mul z))).mono (le_max_right ..)⟩
  · exact mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => (h i x ((b i).mem_of_ne v z)).1)

end Smooth

theorem exp_le_abs (a : ℝ) : Real.exp (2 * a) ≤ Real.exp (2 * |a|) ∧ (Real.exp (2 * a))⁻¹ ≤ Real.exp (2 * |a|) := by
  simp only [← Real.exp_neg, Real.exp_le_exp]; constructor <;> linarith [le_abs_self a, neg_abs_le a]

theorem zpow_le_abs (k : ℤ) : (11 / 10 : ℝ) ^ k ≤ (11 / 10) ^ k.natAbs ∧ ((11 / 10 : ℝ) ^ k)⁻¹ ≤ (11 / 10) ^ k.natAbs := by
  rw [← _root_.zpow_neg, ← zpow_natCast]; constructor <;> exact zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem temperate_move (ha : Bounded R fun i => Real.exp (2 * |a i|)) : Temperate R fun i (x : Coord n) => x.flow (Real.exp (2 * a i)) :=
  temperate_flow (ha.of_nonneg (fun _ => by positivity) fun _ => (exp_le_abs _).1) (ha.of_nonneg (fun _ => by positivity) fun _ => (exp_le_abs _).2)

theorem Coord.Valid.det_block (v : x.Valid) : (fromBlocks x.q x.gᵀ (-x.g) (1 + x.q')).det = (1 + x.q').det * x.Q.det := by
  have := (PosDef.one.add_posSemidef v.q').isUnit.invertible
  simp [det_fromBlocks₂₂, Coord.Q, form]

theorem exists_temperate_density (h : Bounded R S) : ∃ f : ι → Coord n → ℝ, Temperate R f ∧ ∀ i (x : Coord n), x.ShapeLE (S i) → f i x = x.density ^ 2 := by
  have u (a b) : Temperate R fun _ (x : Coord n) => (1 + x.q') a b := (Temperate.const (.const _)).add (temperate_q' a b)
  have v : Temperate R fun _ (x : Coord n) => (fromBlocks x.q x.gᵀ (-x.g) (1 + x.q')).det := .det <| by
    rintro (a | a) (b | b)
    exacts [temperate_q a b, temperate_g b a, (temperate_g a b).neg, u a b]
  have T := Temperate.const (E := Coord n) ((h.pow n).pow 2)
  refine ⟨_, (Temperate.det u).mul (T.mul ((Temperate.fixed hasTemperateGrowth_recip).comp (T.mul v))), fun i x l => ?_⟩
  have o : 1 ≤ (1 + x.q').det := by
    simpa using det_le_of_le (c := 1) (PosDef.one.add_posSemidef l.q') PosSemidef.one (by simpa [quad_add] using quad_nonneg l.q')
  have p := l.posDef.det_pos
  have s := l.pos
  have e := Coord.density_sq l.posDef
  have d := Coord.density_pos l.posDef
  simp only [l.1.det_block]
  rw [recip_eq (e.ge.trans (mul_le_mul (by gcongr; exact l.density_le) (le_mul_of_one_le_left p.le o) p.le (by positivity)))]
  field_simp; linarith

theorem smooth_exactCut (hN : Bounded R fun i => ((N i).size : ℝ)) (hb : Bounded R fun i => (b i).height)
    (hk : Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs) (ha : Bounded R fun i => Real.exp (2 * |a i|)) (d : ∀ i, Datum n (N i)) :
    Smooth R b fun i x => exactCut (N i) (k i) (a i) ((d i).ball x) := by
  have one {y : ℝ} (h : y ≤ 2⁻¹) : step √y = 1 := step_eq_one ((Real.sqrt_le_left (by norm_num)).2 (by linarith))
  have s : (fun y => step √y).HasTemperateGrowth := by
    refine hasTemperateGrowth_of_ends (b := 0) (contDiff_iff_contDiffAt.2 fun y => ?_) le_rfl (fun y h => one (by linarith))
      fun y h => by simpa using step_eq_zero (Real.le_sqrt_of_sq_le (by linarith))
    rcases eq_or_ne y 0 with rfl | z
    · exact (contDiffAt_const (c := 1)).congr_of_eventuallyEq ((eventually_le_nhds (by norm_num)).mono fun _ => one)
    · exact contDiff_step.comp_contDiffAt y (Real.contDiffAt_sqrt z)
  obtain ⟨f, t, e⟩ := exists_temperate_density (n := n) (ha.mul ((Bounded.const 2).mul hb))
  have c : Bounded R fun i => (Nat.card (d i).tors / (11 / 10) ^ k i : ℝ) :=
    ((hN.pow n).of_nonneg (fun _ => by positivity) fun i => by exact_mod_cast (d i).card_tors_le).div (hk.of_nonneg (fun _ => by positivity) fun _ => (zpow_le_abs _).2)
  refine (((Temperate.fixed s).comp ((Temperate.const (c.pow 2)).mul (t.comp (temperate_move ha)))).smoothOn hb).congr fun i x m => ?_
  have l := (Box.heightLE m).1.flow (Real.exp_pos _) (exp_le_abs (a i)).1 (exp_le_abs _).2
  have := Coord.density_pos l.posDef
  rw [e i _ l, ← mul_pow, Real.sqrt_sq (by positivity), exactCut, Datum.move_ball _ (Box.proper m), Datum.density_ball _ l.proper, stepAt, div_mul_eq_mul_div]

theorem Datum.sum_move {N : Window} (d : Datum n N) (F : Coord n → ℝ) (B : AtomicBall n N) (a) :
    d.sum F (B.move a) = d.sum (fun x => F (x.flow (Real.exp (2 * a)))) B := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  rcases eq_or_ne j n with rfl | z
  · simp only [AtomicBall.move_ball, sum_ball, ← Coord.flow_act, ← BallForms.coords_flow]; rfl
  · rw [sum_of_rank _ _ (by simpa), sum_of_rank _ _ (by simpa)]

variable {W W' : ∀ i, AtomicBall n (N i) → ℝ}

theorem weight_reindex (h : Weight R N W) (e : κ → ι) {S : κ → ℝ} (l : Bounded S fun k => R (e k)) : Weight S (fun k => N (e k)) fun k => W (e k) := by
  induction h with
  | const h => exact .const ((h.comp e).trans l)
  | cut h o => exact .cut ((h.comp e).trans l) fun _ => o _
  | frames s d f a b h => exact .frames (fun k => s (e k)) (fun k => d (e k)) (fun k => f (e k)) ((a.comp e).trans l) ((b.comp e).trans l) fun _ => h _
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem basic_reindex (h : Basic R N W) (e : κ → ι) {S : κ → ℝ} (l : Bounded S fun k => R (e k)) : Basic S (fun k => N (e k)) fun k => W (e k) :=
  let ⟨_, a, b, c⟩ := h.moderate; ⟨(h.size.comp e).trans l, weight_reindex h.weight e l, _, (a.comp e).trans l, fun _ => b _, fun _ => c _⟩

variable (R N) in
structure Exceptional (W : ∀ i, AtomicBall n (N i) → ℝ) : Prop where
  size : Bounded R fun i => ((N i).size : ℝ)
  weight : Weight R N W
  height : ∃ r : ι → ℝ, Bounded R r ∧ ∀ i B, W i B ≠ 0 → B.HeightLE (r i)

theorem exceptional_cover_mul (hN : Bounded R fun i => ((N i).size : ℝ)) (h : Bounded R S)
    (s : Smooth (fun p : Σ i, indices n (N i) (S i) => R p.1) (fun p => (atlas n).box p.2.1.1) fun p x => W p.1 (p.2.1.2.1.ball x)) :
    Exceptional R N fun i B => cover (N i) (S i) B * W i B := by
  have l : Bounded (fun p : Σ i, indices n (N i) (S i) => R p.1) fun p => ((atlas n).box p.2.1.1).height :=
    (h.comp _).of_nonneg (fun _ => (Box.height_pos _).le) fun p => mem_indices.1 p.2.2
  obtain ⟨f, M, a, e⟩ := s.onFrames l ((atlas n).temperate.reindex _ l)
  obtain ⟨C, hC⟩ := a.exists_le
  refine ⟨hN, (Weight.frames (J := fun i => indices n (N i) (S i)) (fun _ => .univ) (fun _ j => j.1.2.1) (fun i j => f ⟨i, j⟩)
    (Bounded.self.big.pow C) (by simpa using bounded_indices hN h) fun i j _ => ?_).congr fun i B => ?_,
    _, (Bounded.const 2).mul h, fun i B z => heightLE_of_cover (left_ne_zero_of_mul z)⟩
  · have o := (e ⟨i, j⟩).1
    exact ⟨o.smooth, fun v k l => (o.le v k l).trans (hC _), fun v z => (o.height v z).mono (hC _)⟩
  · rw [cover, Finset.sum_mul, ← Finset.sum_coe_sort (indices ..)]
    exact Finset.sum_congr rfl fun j _ => (Datum.sum_congr fun x p _ => (e ⟨i, j⟩).2 x p.1).trans (Datum.sum_mul_ball ..)

theorem exceptional_cover (hN : Bounded R fun i => ((N i).size : ℝ)) (h : Bounded R S) : Exceptional R N fun i => cover (n := n) (N i) (S i) := by
  simpa using exceptional_cover_mul (n := n) (W := fun _ _ => 1) hN h (.const (.const 1))

namespace Exceptional

theorem congr (h : Exceptional R N W) (e : ∀ i B, W i B = W' i B) : Exceptional R N W' := funext₂ e ▸ h

theorem reindex (h : Exceptional R N W) (e : κ → ι) {S : κ → ℝ} (l : Bounded S fun k => R (e k)) : Exceptional S (fun k => N (e k)) fun k => W (e k) :=
  let ⟨_, a, b⟩ := h.height; ⟨(h.size.comp e).trans l, weight_reindex h.weight e l, _, (a.comp e).trans l, fun _ => b _⟩

theorem basic (h : Exceptional R N W) : Basic R N W := by
  obtain ⟨r, a, b⟩ := h.height
  refine ⟨h.size, h.weight, _, (((Bounded.const (n : ℝ)).add h.size).mul a).big, fun _ => big_pos _, fun i B z =>
    (central_of_height (b i B z) (le_trans ?_ (le_big _))).moderate⟩
  have := (b i B z).one_le
  gcongr (_ + ?_) * _; exact den_le_size _

theorem add (h : Exceptional R N W) (h' : Exceptional R N W') : Exceptional R N fun i B => W i B + W' i B := by
  obtain ⟨r, a, b⟩ := h.height
  obtain ⟨r', a', b'⟩ := h'.height
  refine ⟨h.size, h.weight.add h'.weight, _, a.max a', fun i B z => ?_⟩
  by_cases e : W i B = 0
  exacts [(b' i B (by simpa [e] using z)).mono (le_max_right ..), (b i B e).mono (le_max_left ..)]

theorem mul (h : Exceptional R N W) (h' : Weight R N W') : Exceptional R N fun i B => W i B * W' i B :=
  ⟨h.size, h.weight.mul h', h.height.imp fun _ h => ⟨h.1, fun i B z => h.2 i B (left_ne_zero_of_mul z)⟩⟩

theorem sub (h : Exceptional R N W) (h' : Exceptional R N W') : Exceptional R N fun i B => W i B - W' i B :=
  (h.add (h'.mul (.const (.const (-1))))).congr fun _ _ => by ring

theorem mul_exactCut (h : Exceptional R N W) (hk : Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs) (ha : Bounded R fun i => Real.exp (2 * |a i|)) :
    Exceptional R N fun i B => W i B * exactCut (N i) (k i) (a i) B := by
  obtain ⟨r, u, v⟩ := h.height
  replace u := (Bounded.const 2).mul u
  refine (h.mul (exceptional_cover_mul (W := fun i => exactCut (N i) (k i) (a i)) h.size u (smooth_exactCut (h.size.comp _)
    ((u.comp _).of_nonneg (fun _ => (Box.height_pos _).le) fun p => mem_indices.1 p.2.2) (hk.comp _) (ha.comp _) _)).weight).congr fun i B => ?_
  exact mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => by rw [cover_eq_one (v i B z) le_rfl, one_mul])

end Exceptional

end Tube

namespace Chart

def weight {N : Window} (U : Chart n N) (F : Coord n → ℝ) : AtomicBall n N → ℝ := U.datum.sum fun x => U.box.ω x * F x

theorem total_weight_mul {N : Window} (U : Chart n N) (F : Coord n → ℝ) (W : AtomicBall n N → ℝ) (c : Chain n) :
    c.total N (fun B => U.weight F B * W B) = U.E (fun x => F x * W (U.datum.ball x)) c := by
  simp only [E_eq_total, weight, ← Datum.sum_mul_ball, mul_assoc]

theorem weight_ball {N : Window} (U : Chart n N) (W : AtomicBall n N → ℝ) (B) : U.weight (fun x => W (U.datum.ball x)) B = U.ω B * W B :=
  Datum.sum_mul_ball ..

variable (R) in
structure IsBounded (U : ∀ i, Chart n (N i)) : Prop where
  size : Bounded R fun i => ((N i).size : ℝ)
  height : Bounded R fun i => (U i).height
  temperate : Temperate R fun i => (U i).box.ω

variable {U : ∀ i, Chart n (N i)} {F : ι → Coord n → ℝ}

theorem isBounded {N : Window} (U : Chart n N) : IsBounded R fun _ => U :=
  ⟨.const _, .const _, .fixed (U.box.hasCompactSupport.hasTemperateGrowth U.box.smooth)⟩

theorem isBounded_atlas (hN : Bounded R fun i => ((N i).size : ℝ)) (h : Bounded R fun i => (U i).height) (e : ∀ i, ∃ j, (U i).box = (atlas n).box j) :
    IsBounded R U := by
  choose j e using e
  refine ⟨hN, h, ?_⟩
  simp only [height, e] at h ⊢
  exact (atlas n).temperate.reindex j h

theorem isBounded_of {N : Window} (h : 3 ≤ N.size) : IsBounded (fun i : Index n N => ((atlas n).box i.1).height) (of h) :=
  isBounded_atlas (.const _) .self fun _ => ⟨_, rfl⟩

namespace IsBounded

theorem reindex (h : IsBounded R U) (e : κ → ι) {S : κ → ℝ} (l : Bounded S fun k => R (e k)) : IsBounded S fun k => U (e k) :=
  ⟨(h.size.comp e).trans l, (h.height.comp e).trans l, h.temperate.reindex e l⟩

theorem sheet (h : IsBounded R U) {N' : ι → Window} {U' : ∀ i, Chart n (N' i)} (hN : Bounded R fun i => ((N' i).size : ℝ))
    (e : ∀ i, (U' i).IsSheet (U i)) : IsBounded R U' :=
  ⟨hN, h.height.congr fun i => (e i).height.symm, h.temperate.congr fun i _ => by rw [(e i).box]⟩

theorem exceptional (h : IsBounded R U) (s : Smooth R (fun i => (U i).box) F) : Exceptional R N fun i => (U i).weight (F i) := by
  obtain ⟨f, M, a, e⟩ := s.onFrames h.height h.temperate
  refine ⟨h.size, (Weight.frame (fun i => (U i).datum) a fun i => (e i).1).congr fun i B => Datum.sum_congr fun x p _ => (e i).2 x p.1,
    _, (Bounded.const 2).mul h.height, fun i B z => ?_⟩
  obtain ⟨x, p, rfl, w⟩ := Datum.exists_of_sum_ne z
  exact (Datum.heightLE_ball _ p).2 ⟨1, by simpa using Box.heightLE (Box.mem_of_ne _ p.1 (left_ne_zero_of_mul w))⟩

theorem exceptional_move (h : IsBounded R U) (ha : Bounded R fun i => Real.exp (2 * |a i|)) : Exceptional R N fun i B => (U i).ω (B.move (a i)) := by
  have t := h.temperate.comp (temperate_move ha)
  have back (x : Coord n) (a) : (x.flow (Real.exp (2 * a))).flow (Real.exp (2 * a))⁻¹ = x := by simp [Coord.flow_flow]
  have k {i x} (v : x.Valid) (z : (U i).box.ω (Coord.flow x (Real.exp (2 * a i))) ≠ 0) : x.HeightLE (Real.exp (2 * |a i|) * (2 * (U i).height)) :=
    back x (a i) ▸ (Box.heightLE (Box.mem_of_ne _ (v.flow (Real.exp_pos _).le) z)).flow (by positivity) (exp_le_abs _).2 (by simpa using (exp_le_abs (a i)).1)
  obtain ⟨C, hC⟩ := t.exists_le (ha.mul ((Bounded.const 3).mul h.height)) (fun i x z => by
    have l := (U i).box.norm_le ((U i).box.support z)
    have := (U i).box.height_pos
    have m {s u : ℝ} (p : 0 < s) (b : s ≤ Real.exp (2 * |a i|)) (c : |u| ≤ ‖x.flow (Real.exp (2 * a i))‖) :
        |s * u| ≤ Real.exp (2 * |a i|) * (3 * (U i).height) := by rw [abs_mul, abs_of_pos p]; gcongr; exact c.trans l
    rw [← back x (a i)]
    exact Coord.norm_le (by positivity) (fun u v => by simpa using m one_pos (Real.one_le_exp (by positivity)) (Coord.abs_g_le _ u v))
      (fun u v => m (by positivity) (by simpa using (exp_le_abs (a i)).1) (Coord.abs_q_le _ u v)) fun u v => m (by positivity) (exp_le_abs _).2 (Coord.abs_q'_le _ u v)) 2
  have r := ha.mul ((Bounded.const 2).mul h.height)
  simp only [ω, Datum.sum_move]
  refine ⟨h.size, .frame _ (r.max (Bounded.self.big.pow C)) fun i => ⟨fun _ => (contDiff_infty.1 (t.smooth i) 2).contDiffAt,
    fun _ k l => le_max_of_le_right (hC i _ k l), fun v z => (k v z).mono (le_max_left ..)⟩, _, r, fun i B z => ?_⟩
  obtain ⟨x, p, rfl, w⟩ := Datum.exists_of_sum_ne z
  exact (Datum.heightLE_ball _ p).2 ⟨1, by simpa using k p.1 w⟩

theorem exceptional_ω (h : IsBounded R U) : Exceptional R N fun i => (U i).ω := by simpa using h.exceptional_move (a := fun _ => 0) (.const _)

theorem tame_E (P : Type) [Places n P] (h : IsBounded R U) (s : Smooth R (fun i => (U i).box) F) : BoundedTame R fun i (p : P) => (U i).E (F i) (chain p) :=
  ((h.exceptional s).basic.bounded_total P).congr fun _ _ => (E_eq_total ..).symm

theorem tame_time (P : Type) [Places n P] (h : IsBounded R U) : BoundedTame R fun i (p : P) => (U i).time (chain p) := h.tame_E P (.const (.const 1))

end IsBounded

theorem tame_E (P : Type) [Places n P] {N : Window} (U : Chart n N) {F : Coord n → ℝ} (h : ∀ x ∈ U.box, ContDiffAt ℝ 2 F x) :
    Tame fun p : P => U.E F (chain p) := ((U.isBounded (R := id)).tame_E P (.fixed h)).tame 0

theorem tame_time (P : Type) [Places n P] {N : Window} (U : Chart n N) : Tame fun p : P => U.time (chain p) := U.tame_E P fun _ _ => contDiffAt_const

end Chart

end Grand

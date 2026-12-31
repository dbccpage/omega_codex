import Gln.GaussianModel.FiniteCovers.Converse.Boxes.ConvergenceInProbability
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Basic
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.Means
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.BoundedMarking
import Gln.GaussianModel.Foundations.Motives.Reductions.Reductions

noncomputable section
namespace FiniteCoverTheory.Converse.Boxes
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Set Filter Topology Real
open Integers (placesOver PrimePlace locDist window)

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : GaussianFoundations.Flag α} {B t : ℝ}

theorem dk_four_le_iff_fourth_power (p : 0 ≤ B) : dk 4 y z ≤ .ofReal B ↔ cost (· ^ 4) y z ≤ .ofReal (B ^ 4) := by
  rw [momentDist_le_iff (h := four_pos), ENNReal.ofReal_rpow_of_nonneg p four_pos.le]; simp [show Even 4 by decide, Even.pow_abs]

theorem l2Dist_sq_le_of_l4Dist_le (p : 0 ≤ B) (q : 0 < t) (h : dk 4 y z ≤ .ofReal B) : d2 y z ^ 2 ≤ t * dist y z + (t ^ 2)⁻¹ * B ^ 4 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul q.le,
    ENNReal.ofReal_mul (by positivity), ← cost_diffMean_sq, ← momentDist_one]
  grw [← (dk_four_le_iff_fourth_power p).1 h]
  simp only [dk, cost, inv_one, ENNReal.rpow_one, rpow_one, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun u => ?_
  rw [← ENNReal.ofReal_mul q.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← sq_abs, ← Even.pow_abs (n := 4) (by decide)]
  have n := abs_nonneg (u.1 - u.2)
  generalize |u.1 - u.2| = x at n
  refine ENNReal.ofReal_le_ofReal ((le_total x t).elim (fun l => le_add_of_le_of_nonneg (by nlinarith) (by positivity))
    fun l => le_add_of_nonneg_of_le (by positivity) ((le_inv_mul_iff₀ (by positivity)).2 ?_))
  grw [l]; linarith

end

variable {L : Lin} [World L] {y z : L.SubspaceFlag} {B B' c : ℝ}

theorem momentLE_iff (p : 0 ≤ B) : y.MomentLE (B ^ 4) ↔ dk 4 y 0 ≤ .ofReal B := by rw [dk_four_le_iff_fourth_power p, cost_differenceMean_zero _ (by fun_prop)]; rfl

theorem momentLE_add (p : 0 ≤ B) (q : 0 ≤ B') (h : y.MomentLE (B ^ 4)) (k : z.MomentLE (B' ^ 4)) : (y + z).MomentLE ((B + B') ^ 4) := by
  rw [momentLE_iff (by positivity)] at *
  grw [ENNReal.ofReal_add p q, ← h, ← k, ← momentDist_add_add_le (h := by norm_num), add_zero]

theorem momentLE_smul (h : y.MomentLE B) (p : 0 ≤ c) : (c • y).MomentLE (c ^ 4 * B) := by
  rw [MomentLE, smul_eq _ p, law_comp, lintegral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, ENNReal.ofReal_mul (pow_nonneg p 4), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr; exact h

variable [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes) (P : ℝ)

abbrev rd (ω : PrimePlace L) (y : L.SubspaceFlag) := y.map (redMap ω.2 (D.thick 1 0 ω))

theorem spec (ω : PrimePlace L) : (redMap ω.2 (D.thick 1 0 ω)).IsSpec := isSpec_redMap ..

theorem dk_rd_le_of_momentLE (p : 0 ≤ B) (h : y.MomentLE (B ^ 4)) (ω) : dk 4 (rd D ω y) 0 ≤ .ofReal B := by
  simpa using ((spec D ω).momentDist_map_le (by norm_num) y 0).trans ((momentLE_iff p).1 h)

theorem ae_flagDist : ∀ᵐ ω ∂window D 1 P, ∀ y z, flagDist ω.2 (D.thick 1 0 ω) y z = dist (rd D ω y) (rd D ω z) :=
  Marks.ae_lies.mono fun ω o => o.regular.flagDist_eq (by have := o.pos; have := Integers.log_prime_pos ω.1; unfold PrimeDivisors.thick; positivity)

variable (fy : y.height ≠ ⊤) (fz : z.height ≠ ⊤) in
include fy fz in
theorem integral_loss : ∫ ω, exp P * (dist y z - flagDist ω.2 (D.thick 1 0 ω) y z) ∂window D 1 P ≤
    2 * (y.height.toReal + z.height.toReal - (y ⊓ z).height.toReal - (y ⊔ z).height.toReal) := by
  have m : Measurable (D.thick 1 0) := by fun_prop
  have r (y : L.SubspaceFlag) : Measurable fun t => rk (y t) := Antitone.measurable fun _ _ l => rk_mono (y.antitone l)
  have d : Measurable fun t => dist (y t) (z t) := by simp only [dist_eq_rk]; exact (r (y ⊔ z)).sub (r (y ⊓ z))
  have n (v a t) : 0 ≤ dist (y t) (z t) - locDist v a (y t) (z t) := sub_nonneg.2 (Integers.locDist_le ..)
  have I := integrates_swap (P := window D 1 P) (f := fun _ => exp P) (X := fun ω => dist y z - flagDist ω.2 (D.thick 1 0 ω) y z)
    (k := fun ω t => dist (y t) (z t) - locDist ω.2 (D.thick 1 0 ω) (y t) (z t))
    ((d.comp measurable_snd).sub (measurable_locDist_step y z measurable_fst.snd (m.comp measurable_fst) measurable_snd))
    measurable_const (fun _ => n _ _) (fun _ => (integrates_dist y z).sub ⟨integrable_locDist_step .., rfl⟩) (BddReal.integrable (by fun_prop))
  have fin := ENNReal.add_ne_top.2 ⟨fy, fz⟩
  have J := ((((integrates_ht fy).add (integrates_ht fz)).sub (integrates_ht (ne_top_of_le_ne_top fin (height_inf_le y z)))).sub
    (integrates_ht (ne_top_of_le_ne_top fin (height_sup_le y z)))).mul 2
  rw [← I.2, ← J.2]
  refine integral_mono_ae I.1 J.1 ?_
  filter_upwards [ae_finiteHeight fy, ae_finiteHeight fz] with t a b
  have c := ((cost_lengthBound_sup a b).const_mul zero_le_two).mono (g := fun v a => dist (y t) (z t) - locDist v a (y t) (z t)) le_rfl
    fun v r a p => (r.locLoss_eq p _ _).le
  rw [Marks.integral_window]
  · refine le_trans (Finset.sum_le_sum fun p l => ?_) (c.sum_integral_le D fun q _ => (Integers.log_prime_pos q).le)
    have q : (0 : ℝ) < p := mod_cast p.2.pos
    rw [integral_const_mul, ← mul_assoc]
    simp only [PrimeDivisors.thick, one_mul, exp_zero, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => n ..)
    grw [(Integers.mem_primesIn.1 l).1, exp_log q, div_mul_cancel₀ _ q.ne']
  · exact ((integrable_const _).sub (.of_bound (measurable_locDist_step y z measurable_snd m measurable_const).aestronglyMeasurable (dist (y t) (z t))
      (.of_forall fun v => (norm_of_nonneg (Integers.locDist_nonneg ..)).trans_le (Integers.locDist_le ..)))).const_mul _

theorem exists_bound (fy : y.height ≠ ⊤) (fz : z.height ≠ ⊤) {ε : ℝ} (p : 0 < ε) : ∃ δ, Integrable δ (window D 1 P) ∧ (∀ ω, 0 ≤ δ ω) ∧
    (∀ᵐ ω ∂window D 1 P, dist (rd D ω (y + z)) (rd D ω y + rd D ω z) ≤ δ ω + ε) ∧
      exp P * ∫ ω, δ ω ∂window D 1 P ≤ 2 * (y.height.toReal + z.height.toReal) := by
  obtain ⟨a, b, ⟨e, -, -, δ, i, n, h, s⟩, d⟩ := exists_fold (y := y) (z := z) (p := fun a b => a + b = y + z ∧ a.height ≠ ⊤ ∧ b.height ≠ ⊤ ∧
    ∃ δ, Integrable δ (window D 1 P) ∧ (∀ ω, 0 ≤ δ ω) ∧ (∀ᵐ ω ∂window D 1 P, dist (rd D ω a + rd D ω b) (rd D ω y + rd D ω z) ≤ δ ω) ∧
      exp P * ∫ ω, δ ω ∂window D 1 P ≤ 2 * (y.height.toReal + z.height.toReal - a.height.toReal - b.height.toReal)) (by
    rintro a b c ⟨e, fa, fb, δ, i, n, h, s⟩
    have fin := ENNReal.add_ne_top.2 ⟨fa, fb⟩
    have j : Integrable (fun ω => dist a b - flagDist ω.2 (D.thick 1 0 ω) a b) (window D 1 P) := BddReal.integrable (by fun_prop)
    simp only [rd, map_shift, shift_add, add_shift, shift_shift, add_neg_cancel, neg_add_cancel, shift_zero, height_shift, Flag.inf_add_sup]
    refine ⟨e, ne_top_of_le_ne_top fin (height_inf_le a b), ne_top_of_le_ne_top fin (height_sup_le a b), _, j.add i,
      fun ω => add_nonneg (sub_nonneg.2 (flagDist_le_dist ..)) (n ω), ?_, ?_⟩
    · filter_upwards [h, ae_flagDist D P] with ω h k
      refine (dist_triangle _ (rd D ω a + rd D ω b) _).trans (add_le_add ?_ h)
      rw [← Flag.inf_add_sup (rd D ω a)]
      refine (dist_triangle _ (rd D ω a ⊓ rd D ω b + rd D ω (a ⊔ b)) _).trans ((add_le_add (dist_add_le ..)
        (by simpa only [add_comm (rd D ω a ⊓ rd D ω b)] using dist_add_le (rd D ω (a ⊔ b)) (rd D ω a ⊔ rd D ω b) (rd D ω a ⊓ rd D ω b))).trans ?_)
      have u := congrArg mean (Flag.inf_add_sup a b)
      have v := congrArg mean (Flag.inf_add_sup (rd D ω a) (rd D ω b))
      simp only [k]
      rw [Flag.dist_of_le (y := rd D ω (a ⊓ b)) fun _ => (redMap ..).inf_le .., dist_comm,
        Flag.dist_of_le (z := rd D ω (a ⊔ b)) fun _ => (redMap ..).le_sup .., dist_eq_inf, dist_eq_inf]
      simp only [mean_add, (spec D ω).mean] at u v ⊢; linarith
    · have := integral_loss D P fa fb
      rw [integral_const_mul] at this; rw [integral_add' j i]; linarith) ⟨rfl, fy, fz, 0, by simp⟩ (half_pos p)
  refine ⟨δ, i, n, h.mono fun ω h => ?_, by linarith [a.height.toReal_nonneg, b.height.toReal_nonneg]⟩
  have u := ((spec D ω).dist_le _ _).trans (dist_add_le a b b)
  have v := (dist_add_le _ _ (rd D ω b)).trans ((spec D ω).dist_le b a)
  rw [e, Flag.add_self, Flag.map_smul, ← Flag.add_self] at u
  refine (dist_triangle4 _ (rd D ω b + rd D ω b) (rd D ω a + rd D ω b) _).trans ?_
  linarith [dist_comm a b]

def span (n : ℕ) : ℝ := n * log 4

structure HasSmallHeightModerateMoment (n : ℕ) (y : L.SubspaceFlag) : Prop where
  height : y.height ≤ .ofReal (exp (span n - √n / 2))
  moment : y.MomentLE ((n ^ 3) ^ 4)

variable {I : Type*} {l : Filter I} {n : I → ℕ} {y z : I → L.SubspaceFlag}

variable (l n) in
abbrev places : Filter (I × PrimePlace L) := mostly l fun i => window D 1 (span (n i))

variable (t : Tendsto n l atTop) (hy : ∀ᶠ i in l, HasSmallHeightModerateMoment (n i) (y i)) (hz : ∀ᶠ i in l, HasSmallHeightModerateMoment (n i) (z i))
include t hy hz

theorem small_dist_add (k : ℕ) : Small (places D l n) fun x => n x.1 ^ k * dist (rd D x.2 (y x.1 + z x.1)) (rd D x.2 (y x.1) + rd D x.2 (z x.1)) := by
  have h : Small (places D l n) fun x =>
      n x.1 ^ k * dist (rd D x.2 (y x.1 + z x.1)) (rd D x.2 (y x.1) + rd D x.2 (z x.1)) - n x.1 ^ k * exp (-(1 / 2) * √(n x.1)) := by
    refine (((tendsto_margin k one_half_pos).toSmall.comp t).const_mul 4).mostly_of_le ?_
    filter_upwards [hy, hz] with i a b
    obtain ⟨δ, j, p, h, s⟩ := exists_bound D (span (n i)) (ne_top_of_le_ne_top (by simp) a.height) (ne_top_of_le_ne_top (by simp) b.height)
      (exp_pos (-(1 / 2) * √(n i)))
    refine ⟨_, j.const_mul (n i ^ k), h.mono fun ω h => ⟨mul_nonneg (by positivity) (p ω), by grw [h]; linarith⟩, ?_⟩
    grw [ENNReal.toReal_le_of_le_ofReal (exp_pos _).le a.height, ENNReal.toReal_le_of_le_ofReal (exp_pos _).le b.height,
      show span (n i) - √(n i) / 2 = span (n i) + -(1 / 2) * √(n i) by ring, exp_add] at s
    rw [integral_const_mul, mul_left_comm]
    gcongr
    exact le_of_mul_le_mul_left (by linarith) (exp_pos (span (n i)))
  exact (h.add ((tendsto_margin k one_half_pos).toSmall.comp (t.comp tendsto_mostly))).mono (by simp)

theorem small_cube_add : Small (places D l n) fun x => n x.1 ^ 3 * d2 (rd D x.2 (y x.1 + z x.1)) (rd D x.2 (y x.1) + rd D x.2 (z x.1)) := by
  refine .of_sq (((small_dist_add D t hy hz 16).add
    ((((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).mono_right (by simp)).toSmall.comp (t.comp tendsto_mostly) |>.const_mul 256)).of_le ?_)
  filter_upwards [tendsto_mostly.eventually (hy.and (hz.and (t.eventually_gt_atTop 0)))] with ⟨i, ω⟩ ⟨a, b, p⟩
  have q : (0 : ℝ) ≤ n i ^ 3 := by positivity
  have : dk 4 (rd D ω (y i + z i)) (rd D ω (y i) + rd D ω (z i)) ≤ .ofReal (n i ^ 3 + n i ^ 3 + (n i ^ 3 + n i ^ 3)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (momentDist_triangle (y := 0) (h := by norm_num) ..).trans (add_le_add (dk_rd_le_of_momentLE D (by positivity) (momentLE_add q q a.moment b.moment) ω) ?_)
    rw [momentDist_comm, ← add_zero (0 : GaussianFoundations.Flag _), ENNReal.ofReal_add q q]
    exact (momentDist_add_add_le (h := by norm_num) ..).trans (add_le_add (dk_rd_le_of_momentLE D q a.moment ω) (dk_rd_le_of_momentLE D q b.moment ω))
  dsimp only [Function.comp] at p ⊢
  grw [mul_pow, l2Dist_sq_le_of_l4Dist_le (t := n i ^ 10) (by positivity) (by positivity) this]
  field_simp; linarith

theorem small_add : Small (places D l n) fun x => d2 (rd D x.2 (y x.1 + z x.1)) (rd D x.2 (y x.1) + rd D x.2 (z x.1)) :=
  (small_cube_add D t hy hz).of_le (((t.comp tendsto_mostly).eventually_ge_atTop 1).mono fun _ p =>
    le_mul_of_one_le_left (d2_nonneg ..) (one_le_pow₀ (mod_cast p)))

theorem small_pair : Small (places D l n) fun x => pair (rd D x.2 (y x.1)) (rd D x.2 (z x.1)) - pair (y x.1) (z x.1) := by
  refine ((small_cube_add D t hy hz).const_mul 4).of_le ?_
  filter_upwards [tendsto_mostly.eventually (hy.and (hz.and (t.eventually_gt_atTop 0)))] with ⟨i, ω⟩ ⟨a, b, p⟩
  dsimp only at *
  have q : (0 : ℝ) < n i ^ 3 := by positivity
  have norm {y : L.SubspaceFlag} (h : HasSmallHeightModerateMoment (n i) y) : ‖y‖ ≤ 2 * n i ^ 3 := by
    have := l2Dist_sq_le_of_l4Dist_le q.le q ((momentLE_iff q.le).1 h.moment)
    generalize (n i : ℝ) ^ 3 = B at *
    grw [Averages.dist_le_d2, d2_zero, show (B ^ 2)⁻¹ * B ^ 4 = B ^ 2 by field_simp] at this
    nlinarith
  have u := Flag.norm_add_sq (y i) (z i)
  have v := Flag.norm_add_sq (rd D ω (y i)) (rd D ω (z i))
  have w := Flag.norm_add_le (rd D ω (y i)) (rd D ω (z i))
  have d := (abs_le.1 (abs_norm_sub_le (rd D ω (y i + z i)) (rd D ω (y i) + rd D ω (z i)))).1
  simp only [(spec D ω).norm] at v w d
  have := mul_le_mul (a := ‖rd D ω (y i) + rd D ω (z i)‖ - ‖y i + z i‖) (c := ‖rd D ω (y i) + rd D ω (z i)‖ + ‖y i + z i‖) (d := 8 * n i ^ 3) (by linarith)
    (by linarith [norm a, norm b, Flag.norm_add_le (y i) (z i)]) (add_nonneg (Flag.norm_nonneg _) (Flag.norm_nonneg _))
    (d2_nonneg (rd D ω (y i + z i)) (rd D ω (y i) + rd D ω (z i)))
  linarith

end FiniteCoverTheory.Converse.Boxes

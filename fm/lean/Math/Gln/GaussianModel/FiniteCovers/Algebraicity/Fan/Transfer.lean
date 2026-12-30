import Gln.GaussianModel.FiniteCovers.Algebraicity.Fan.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.Fan.TowerParameters
import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Basic
import Gln.GaussianModel.Foundations.Motives.Boxes.ThinMarks
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Fan
open Shtuka₂ FiniteCoverTheory.Flags Real Av Filter
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (d2)
open GaussianFoundations.Motives.Boxes (gauss4 lintegral_gauss4)
variable {G Ω : Type} (W : Marked G) {d : Nat.Primes →₀ ℝ} {n t k : ℕ}

def deep (d : Nat.Primes →₀ ℝ) (c : Nat.Primes → W.Flag Ω) (v : ℕ × G) : W.Flag Ω :=
  if h : v.1.Prime then ((d ⟨v.1, h⟩ : ℝ) • c ⟨v.1, h⟩) else 0

theorem isMarking_deep (d) (c : Nat.Primes → W.Flag Ω) : IsMarking W.Split (deep W d c) :=
  ⟨⟨d.support.image (·.1), fun v m => dite_eq_right_iff.2 fun h =>
    dil_nonpos (Finsupp.notMem_support_iff.1 fun k => m (Finset.mem_image.2 ⟨_, k, rfl⟩)).le _⟩, fun _ _ _ _ => rfl⟩

variable [Finite Ω] [Nonempty Ω]

def mix (d : Nat.Primes →₀ ℝ) (c : Nat.Primes → W.Flag Ω) : W.Flag Ω := ((d.degree⁻¹ : ℝ) • av (deep W d c))

theorem fan_eq (x Δ) : fan W n t k x Δ = mix W (flat x Δ) fun p => turn W.toSystem (oddUnit n p ^ k) (box W.toSystem n t) := by
  rw [fan, mix, degree_flat]
  congr 2
  funext v
  unfold marking deep
  by_cases h : v.1.Prime
  · rw [dite_eq_left h, flat_apply]
    split_ifs
    exacts [rfl, (dil_nonpos le_rfl _).symm]
  · rw [dite_eq_right h, ite_eq_right fun m : v.1 ∈ window x => h (Finset.mem_filter.1 m).2]

variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes)

structure Sits (e : W.Flag Ω → L.SubspaceFlag) : Prop where
  d2_eq : ∀ y z, d2 (e y) (e z) = dist y z
  map_dil : ∀ s y, e ((s : ℝ) • y : GaussianFoundations.Flag _) = s • e y
  law_eq : ∀ y, (e y).law = y.law
  neutral : ∀ y, Av.Neutral y → (e y).In (GaussianFoundations.Neutral ·)
  move : ∀ γ : Equiv.Perm Ω, ∃ τ : GaussianFoundations.Motives.Aut L, ∀ y, e (W.move γ y) = τ • e y
  mapAverage : ∀ d : Nat.Primes →₀ ℝ, (∀ p, 0 ≤ d p) → ∀ c, e (av (deep W d c)) = GaussianFoundations.Motives.average D d 1 fun ω => e (c ω.1)

variable {W D}

theorem Sits.map_mix [GaussianFoundations.Motives.Averages L] {e : W.Flag Ω → L.SubspaceFlag} (h : Sits W D e) (k : Depths d) (c) :
    e (mix W d c) = blend D d fun p => e (c p) := by
  rw [mix, h.map_dil, h.mapAverage d k.nonneg, k.average_eq D one_pos fun p => e (c p), GaussianFoundations.Flag.smul_smul _ (inv_pos.2 k.pos).le k.pos.le,
    inv_mul_cancel₀ k.pos.ne', GaussianFoundations.Flag.one_smul, one_smul]

theorem Sits.sway_mix_le_of_forall_le [Finite G] [GaussianFoundations.Motives.Averages L] [AddCommGroup Ω] {e : W.Flag (Ω × Ω) → L.SubspaceFlag} (h : Sits W D e) (k : Depths d)
    {c c' : Nat.Primes → W.Flag Ω} {δ : ℝ} (l : ∀ p, d p ≠ 0 → shearDisplacement W.toSystem (c' p) (c p) ≤ δ) :
    shearDisplacement W.toSystem (mix W d c') (mix W d c) ≤ δ := by
  have a : W.oplus (mix W d c') (mix W d c) = mix W d fun p => W.oplus (c' p) (c p) := by
    rw [mix, mix, mix, ← W.dil_oplus, ← W.average_oplus (isMarking_deep ..) (isMarking_deep ..)]
    congr 2
    funext v
    unfold deep
    split_ifs
    exacts [(W.dil_oplus ..).symm, by simp]
  have b (c : Nat.Primes → W.Flag (Ω × Ω)) : W.move slide (mix W d c) = mix W d fun p => W.move slide (c p) := by
    rw [mix, mix, W.move_dil, ← W.average_move _ (isMarking_deep ..)]
    congr 2
    funext v
    unfold deep
    split_ifs
    exacts [W.move_dil .., by simp]
  rw [shearDisplacement, a, b, ← h.d2_eq, h.map_mix k, h.map_mix k]
  exact k.d2_le D fun p m => (h.d2_eq ..).trans_le (l p m)

theorem Sits.orbit {e : W.Flag (ZMod (2 ^ n)) → L.SubspaceFlag} (h : Sits W D e) (le : t ≤ n) (big : |gauss4| ≤ n) (k : ℕ) :
    (Orbit fun u => e (turn W.toSystem (u ^ k) (box W.toSystem n t))) ∧ ∀ y, ‖e y‖ = ‖(y : GaussianFoundations.Flag _)‖ := by
  have norm (y) : ‖e y‖ = ‖(y : GaussianFoundations.Flag _)‖ := by
    have := h.map_dil 0 y
    rw [dil_nonpos le_rfl, GaussianFoundations.Flag.zero_smul] at this
    rw [FiniteCoverTheory.Flags.norm_eq_dist y, ← h.d2_eq, this, GaussianFoundations.Flag.d2_zero]
  have chart (u) : IsChartFlag W.toSystem (turn W.toSystem u (box W.toSystem n t)) :=
    let ⟨_, c, h, e⟩ := box_eq_chart W.toSystem le; e ▸ (isChartFlag_chart _ h c).move _
  have small (u) : ‖turn W.toSystem u (box W.toSystem n t)‖ ^ 2 ≤ n := by
    rw [turn, W.size_move, size_box _ le]
    exact (mul_le_of_le_one_right t.cast_nonneg (by linarith [log_two_lt_d9])).trans (mod_cast le)
  have law {y : W.Flag (ZMod (2 ^ n))} (c : IsChartFlag W.toSystem y) : (e y).law = ProbabilityTheory.gaussianReal 0 (‖(y : GaussianFoundations.Flag _)‖ ^ 2).toNNReal := by
    obtain ⟨_, _, q, c, hq, rfl⟩ := c
    rw [h.law_eq, ← W.displ_zero_chart hq c]
  refine ⟨⟨fun u => h.neutral _ (chart _).neutral, fun u => ?_, fun u => ?_, norm _ ▸ small _, fun u => (h.move (u ^ k).mulLeft).imp fun τ g v => ?_⟩, norm⟩
  · rw [GaussianFoundations.Flag.mean, law (chart _), ProbabilityTheory.integral_id_gaussianReal]
  · rw [GaussianFoundations.Flag.MomentLE, law (chart _), lintegral_gauss4, coe_toNNReal _ (sq_nonneg _), pow_succ (n : ℝ)]
    grw [le_abs_self gauss4, small, big]
  · rw [mul_pow, ← turn_turn, ← g]; rfl

theorem hasFans_of [Finite G] [GaussianFoundations.Motives.PrimeWeights] [GaussianFoundations.SlidingFunctions.Averaging L] [GaussianFoundations.Motives.Averages L] {Z : GaussianFoundations.Flow}
    (T : GaussianFoundations.SlidingFunctions.Tower D Z) [GaussianFoundations.SlidingFunctions.Values T] (sits : ∀ (Ω : Type) [Finite Ω] [Nonempty Ω], ∃ e : W.Flag Ω → L.SubspaceFlag, Sits W D e) :
    HasFans W := by
  obtain ⟨C, C1, frame⟩ := eventually_frame T
  have lim := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [frame, lim.eventually_ge_atTop |gauss4|, (tendsto_log_atTop.comp lim).eventually_ge_atTop 10,
    (tendsto_log_atTop.comp lim).eventually_ge_atTop (1e17 * C ^ 2)] with n frame big (ten : _ ≤ log n) (huge : _ ≤ log n) t k x Δ ht hk lo up pos
  obtain ⟨e, h⟩ := sits (ZMod (2 ^ n))
  obtain ⟨_, h₂⟩ := sits (ZMod (2 ^ n) × ZMod (2 ^ n))
  have k1 : (1 : ℝ) ≤ k := mod_cast hk
  have sq : 100 ≤ log n ^ 2 := by nlinarith
  have kl := mul_le_mul_of_nonneg_left sq k.cast_nonneg
  set δ := 10000 * √(2 * (k * (10 * log n ^ 2) + 3)) with hδ
  have δ1 : 1 ≤ δ := by linarith [one_le_sqrt.2 (show 1 ≤ 2 * (k * (10 * log n ^ 2) + 3) by linarith)]
  have δ2 : δ ^ 2 ≤ 1e10 * (k * log n ^ 2) := by rw [hδ, mul_pow, sq_sqrt (by positivity)]; linarith
  replace frame {t} (ht : t ≤ n) := frame _ δ (h.orbit ht big k).1 δ1 fun q odd le => by
    rw [h.d2_eq, one_pow, turn_one]
    exact dist_turn_box W.toSystem (c := q ^ k) ht (by simp [val_oddUnit odd]) (by positivity)
      (by rw [exp_nat_mul, Nat.cast_pow]; gcongr; exact le_exp_of_log_le le)
  have far := (frame ht).far
  have l : 9 * log n ^ 2 + 1 ≤ x := by nlinarith
  have low := (frame ht).low
  have f := far.fills_flat (x := x) (by linarith) pos
  refine ⟨?_, fun t' x' gap up' fit => ?_⟩
  · have := (frame ht).norm_sq_sub_spread_le l f
    rw [spread, ← h.map_mix f.depths, (h.orbit ht big k).2, (h.orbit ht big k).2, one_pow, turn_one, size_box _ ht, ← fan_eq] at this
    linarith [mul_le_mul_of_nonneg_right (show 1e17 ≤ log n by nlinarith) (show 0 ≤ k * log n ^ 2 by positivity)]
  have ht' : t' ≤ n := le_trans (Nat.cast_le (α := ℝ).1 <| le_of_mul_le_mul_right
    (by linarith [mul_le_mul_of_nonneg_left (show x + 1 ≤ x' by linarith) k.cast_nonneg]) (log_pos one_lt_two)) ht
  have f' := far.fills_flat (x := x') (by linarith) pos
  have F : log n ≤ C * log n := le_mul_of_one_le_left (by linarith) C1
  obtain ⟨d, g, hd, good, near', near⟩ := (frame ht).nested (frame ht') l (by linarith) f f' <| abs_le.2
    ⟨by linarith [log_le_log (by linarith) up', log_nonneg (x := x) (by linarith)],
      by linarith [log_le_log (by linarith) up, log_nonneg (x := x') (by linarith)]⟩
  have close {y} {c : Nat.Primes → Nat.Primes → W.Flag _} {r : ℝ} (l : d2 (e y) (blend D d fun p => blend D (g p) fun q => e (c p q)) ≤ r) :
      dist y (mix W d fun p => mix W (g p) (c p)) ≤ r := by
    rw [← h.d2_eq, h.map_mix hd]
    exact (GaussianFoundations.Flag.d2_triangle ..).trans <| (add_le_add l (hd.d2_le D (e := 0) fun p m => by simp [h.map_mix (good p m).2.2])).trans_eq (add_zero _)
  rw [spread, ← h.map_mix f.depths, ← fan_eq] at near
  rw [spread, ← h.map_mix f'.depths, ← fan_eq] at near'
  have le : shearDisplacement W.toSystem (fan W n t' k x' Δ) (fan W n t k x Δ) ≤ 3000 * δ * (C * log n) := by
    refine (shearDisplacement_le ..).trans <| (add_le_add (h₂.sway_mix_le_of_forall_le (δ := δ) hd fun p m => h₂.sway_mix_le_of_forall_le (good p m).2.2 fun q _ => ?_)
      (mul_le_mul_of_nonneg_left (add_le_add (close near') (close near)) zero_le_two)).trans (by nlinarith)
    obtain ⟨odd, le, -⟩ := good p m
    have p0 := GaussianFoundations.Integers.prime_pos p
    rw [mul_comm, mul_pow, ← turn_turn, sway_turn_turn]
    refine (sway_turn_box_le W.toSystem (c := p ^ k) (a := k) ht ht' (by simp [val_oddUnit (p.2.odd_of_ne_two odd)]) k.cast_nonneg ?_).trans
      (by rw [hδ]; gcongr; linarith)
    rw [Nat.cast_pow, ← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_exp, log_pow, log_pow, log_pow]
    linarith [mul_le_mul_of_nonneg_left le k.cast_nonneg]
  refine (pow_le_pow_left₀ dist_nonneg le 2).trans ?_
  linarith [mul_le_mul_of_nonneg_right δ2 (sq_nonneg (C * log n)), show 0 ≤ k * log n ^ 5 by positivity,
    mul_le_mul_of_nonneg_right huge (show 0 ≤ k * log n ^ 4 by positivity)]

end FiniteCoverTheory.DivisibilityMarkings.Fan

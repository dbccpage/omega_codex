import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Exponential
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Defs


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem padicValNat_factorial_lt_self {n : ℕ} (hn : n ≠ 0) : padicValNat p n.factorial < n :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hp.out.one_lt)) (sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := p) hn)
variable {E : Type} [NormedRing E] [NormedAlgebra ℚ_[p] E]

theorem mem_expSeries_eball_of_norm_lt_inv_prime {x : E} (hx : ‖x‖ < (p : ℝ)⁻¹) : x ∈ Metric.eball (0 : E) (expSeries ℚ_[p] E).radius := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let r : NNReal := ⟨(p : ℝ)⁻¹, by positivity⟩
  have hr : (r : ENNReal) ≤ (expSeries ℚ_[p] E).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ (max 1 ‖(1 : E)‖) fun n => ?_
    have a : ‖expSeries ℚ_[p] E n‖ ≤ (p : ℝ) ^ padicValNat p n.factorial * max 1 ‖(1 : E)‖ := by
      rw [expSeries, norm_smul, ex_fac]
      exact mul_le_mul_of_nonneg_left ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (by positivity)
    have b : (p : ℝ) ^ padicValNat p n.factorial ≤ p ^ n := by
      refine pow_le_pow_right₀ p1.le ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact (padicValNat_factorial_lt_self hn).le
    have c : ((r : ℝ)) ^ n = ((p : ℝ) ^ n)⁻¹ := inv_pow _ n
    rw [c, mul_inv_le_iff₀ (by positivity), mul_comm]
    exact a.trans (mul_le_mul_of_nonneg_right b (by positivity))
  rw [Metric.mem_eball, edist_zero_right]
  refine lt_of_lt_of_le ?_ hr
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)]
  exact hx
variable [IsUltrametricDist E]
variable [CompleteSpace E]

theorem e_key_atEveryPrime {q : ℝ} (hq : q < (p : ℝ)⁻¹) {x y : E} (b : E) (hx : ‖x‖ ≤ q) (hy : ‖y‖ ≤ q) :
    ‖b * exp x - exp y * b - (b * x - y * b)‖ ≤ p * q * ‖b * x - y * b‖ := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have q0 := (norm_nonneg _).trans hx
  have h := ((expSeries_hasSum_exp_of_mem_ball' x (mem_expSeries_eball_of_norm_lt_inv_prime (hx.trans_lt hq))).mul_left b).sub ((expSeries_hasSum_exp_of_mem_ball' y (mem_expSeries_eball_of_norm_lt_inv_prime (hy.trans_lt hq))).mul_right b)
  have h' := (hasSum_nat_add_iff' 2).2 h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, mul_one, one_mul,
    sub_self, zero_add] at h'
  rw [← h'.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_smul, ex_fac]
  have v := padicValNat_factorial_lt_self (p := p) (n := n + 2) (by omega)
  have a : (p : ℝ) ^ padicValNat p (n + 2).factorial ≤ p ^ (n + 1) := pow_le_pow_right₀ p1.le (by omega)
  refine (mul_le_mul a (ex_pow b hx hy (n + 1)) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_left_comm, ← mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) ((lt_inv_mul_iff₀ (by positivity)).1 (hq.trans_eq (mul_one _).symm)).le n.succ_ne_zero) (norm_nonneg _)

theorem norm_mul_exp_sub_exp_mul_eq {x y : E} (b : E) (hx : ‖x‖ < (p : ℝ)⁻¹) (hy : ‖y‖ < (p : ℝ)⁻¹) : ‖b * exp x - exp y * b‖ = ‖b * x - y * b‖ := by
  have k := e_key_atEveryPrime (max_lt hx hy) b (le_max_left _ _) (le_max_right _ _)
  rcases (norm_nonneg (b * x - y * b)).eq_or_lt with z | z
  · rw [← z, mul_zero, norm_le_zero_iff, sub_eq_zero] at k
    rw [k]
  · have l := k.trans_lt (mul_lt_of_lt_one_left z ((lt_inv_mul_iff₀ (Nat.cast_pos.2 hp.out.pos)).1 ((max_lt hx hy).trans_eq (mul_one _).symm)))
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne
    rwa [sub_add_cancel, max_eq_right l.le] at this

theorem exists_exp_eq_of_norm_sub_one_lt_inv_prime {u : E} (hu : ‖u - 1‖ < (p : ℝ)⁻¹) : ∃ x, ‖x‖ < (p : ℝ)⁻¹ ∧ exp x = u := by
  have q1 : p * ‖u - 1‖ < 1 := (lt_inv_mul_iff₀ (Nat.cast_pos.2 hp.out.pos)).1 (hu.trans_eq (mul_one _).symm)
  have q0 := norm_nonneg (u - 1)
  let f : E → E := fun x => x + (u - exp x)
  let s : Set E := Metric.closedBall 0 ‖u - 1‖
  have m : Set.MapsTo f s s := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx ⊢
    have a := norm_mul_exp_sub_exp_mul_eq 1 (x := 0) (norm_zero.trans_lt (q0.trans_lt hu)) (hx.trans_lt hu)
    simp only [exp_zero, mul_one, mul_zero, zero_sub, norm_neg] at a
    have e : f x = x + ((u - 1) + (1 - exp x)) := by simp only [f]; abel
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl (a.le.trans hx))))
  have c : ContractingWith ⟨p * ‖u - 1‖, by positivity⟩ (m.restrict f s s) := by
    refine ⟨q1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have a := e_key_atEveryPrime hu 1 (mem_closedBall_zero_iff.1 y.2) (mem_closedBall_zero_iff.1 x.2)
    simp only [one_mul, mul_one] at a
    rw [dist_comm x y, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    refine le_of_eq_of_le (congrArg _ ?_) a
    change x.1 + (u - exp x.1) - (y.1 + (u - exp y.1)) = _
    abel
  obtain ⟨x, hx, fx, -⟩ := c.exists_fixedPoint' Metric.isClosed_closedBall.isComplete m (x := 0) (Metric.mem_closedBall_self q0) (edist_ne_top _ _)
  refine ⟨x, (mem_closedBall_zero_iff.1 hx).trans_lt hu, ?_⟩
  have : x + (u - exp x) = x := fx
  rw [add_eq_left, sub_eq_zero] at this
  exact this.symm

omit [IsUltrametricDist E] [CompleteSpace E] in
theorem mem_eball_expSeries_radius_of_norm_le_atEveryPrime (_ : 2 ≤ p) {x : E} (hx : ‖x‖ ≤ (p : ℝ)⁻¹ ^ 2) : x ∈ Metric.eball (0 : E) (expSeries ℚ_[p] E).radius := mem_expSeries_eball_of_norm_lt_inv_prime (hx.trans_lt inv_prime_pow_two_lt_inv_prime)

theorem norm_mul_exp_sub_exp_mul_atEveryPrime (_ : 2 ≤ p) {x y : E} (b : E) (hx : ‖x‖ ≤ (p : ℝ)⁻¹ ^ 2) (hy : ‖y‖ ≤ (p : ℝ)⁻¹ ^ 2) : ‖b * exp x - exp y * b‖ = ‖b * x - y * b‖ := norm_mul_exp_sub_exp_mul_eq b (hx.trans_lt inv_prime_pow_two_lt_inv_prime) (hy.trans_lt inv_prime_pow_two_lt_inv_prime)

theorem exists_exp_eq_of_norm_sub_one_le_atEveryPrime (_ : 2 ≤ p) {u : E} (hu : ‖u - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) : ∃ x, ‖x‖ ≤ (p : ℝ)⁻¹ ^ 2 ∧ exp x = u :=
  (exists_exp_eq_of_norm_sub_one_lt_inv_prime (hu.trans_lt inv_prime_pow_two_lt_inv_prime)).imp fun x h => ⟨by simpa [h.2] using (norm_mul_exp_sub_exp_mul_eq 1 h.1 (y := 0) (norm_zero.trans_lt (inv_prime_pow_two_pos.trans inv_prime_pow_two_lt_inv_prime))).symm.trans_le (by simpa [h.2] using hu), h.2⟩

end

theorem ex_holds₂_atEveryPrime : PadicExponentialAtEveryPrime := fun _ _ _ _ _ _ _ h2 _ => ⟨fun x _ hx hy => ⟨expSeries_hasSum_exp_of_mem_ball' x (mem_eball_expSeries_radius_of_norm_le_atEveryPrime h2 hx), by simpa only [one_mul, mul_one] using norm_mul_exp_sub_exp_mul_atEveryPrime h2 1 hx hy,
  fun c => exp_add_of_commute_of_mem_ball c (mem_eball_expSeries_radius_of_norm_le_atEveryPrime h2 hx) (mem_eball_expSeries_radius_of_norm_le_atEveryPrime h2 hy)⟩, fun _ hu => exists_exp_eq_of_norm_sub_one_le_atEveryPrime h2 hu⟩

theorem ey_holds₂_atEveryPrime : ExponentialIntertwinersAtEveryPrime := fun p _ E _ _ _ _ h2 _ x hx => ⟨fun _ b hy => norm_mul_exp_sub_exp_mul_atEveryPrime h2 b hx hy, fun E' _ _ _ _ _ f hf => by
  rw [exp_eq_tsum ℚ_[p] (𝔸 := E')]
  refine ((expSeries_hasSum_exp_of_mem_ball' x (mem_eball_expSeries_radius_of_norm_le_atEveryPrime h2 hx)).map f hf).tsum_eq.symm.trans ?_
  simp only [Function.comp_def, map_inv_natCast_smul f ℚ_[p] ℚ_[p], map_pow]⟩

end ProPGrothendieck.SenTheoryCharts

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Defs

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {p : ℕ} [hp : Fact p.Prime]
theorem ex_fac (n : ℕ) : ‖(n.factorial : ℚ_[p])⁻¹‖ = (p : ℝ) ^ padicValNat p n.factorial := by
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 n.factorial_ne_zero), Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
theorem ex_val (h2 : p ≠ 2) {n : ℕ} (hn : n ≠ 0) : 2 * padicValNat p n.factorial < n := by
  have := hp.out.two_le
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) (sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := p) hn)
private theorem ex_p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
variable {E : Type} [NormedRing E] [NormedAlgebra ℚ_[p] E]
theorem ex_ball (h2 : p ≠ 2) {x : E} (hx : ‖x‖ ≤ (p : ℝ)⁻¹) : x ∈ Metric.eball (0 : E) (expSeries ℚ_[p] E).radius := by
  have p1 := ex_p1 (p := p)
  set s := Real.sqrt p with hs
  have s1 : 1 < s := Real.lt_sqrt_of_sq_lt (by simpa using p1)
  have ss : s ^ 2 = p := Real.sq_sqrt (by linarith)
  have sp : s < p := by nlinarith
  let r : NNReal := ⟨s⁻¹, by positivity⟩
  have hr : (r : ENNReal) ≤ (expSeries ℚ_[p] E).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ (max 1 ‖(1 : E)‖) fun n => ?_
    have a : ‖expSeries ℚ_[p] E n‖ ≤ (p : ℝ) ^ padicValNat p n.factorial * max 1 ‖(1 : E)‖ := by
      rw [expSeries, norm_smul, ex_fac]
      exact mul_le_mul_of_nonneg_left ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (by positivity)
    have b : (p : ℝ) ^ padicValNat p n.factorial ≤ s ^ n := by
      rw [← ss, ← pow_mul]
      refine pow_le_pow_right₀ s1.le ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact (ex_val h2 hn).le
    have c : ((r : ℝ)) ^ n = (s ^ n)⁻¹ := inv_pow s n
    rw [c, mul_inv_le_iff₀ (by positivity), mul_comm]
    exact a.trans (mul_le_mul_of_nonneg_right b (by positivity))
  rw [Metric.mem_eball, edist_zero_right]
  refine lt_of_lt_of_le ?_ hr
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)]
  exact hx.trans_lt (inv_strictAnti₀ (by linarith) sp)
variable [IsUltrametricDist E]
omit [NormedAlgebra ℚ_[p] E] in
theorem ex_pow {x y : E} {q : ℝ} (b : E) (hx : ‖x‖ ≤ q) (hy : ‖y‖ ≤ q) (n : ℕ) : ‖b * x ^ (n + 1) - y ^ (n + 1) * b‖ ≤ ‖b * x - y * b‖ * q ^ n := by
  have q0 : 0 ≤ q := (norm_nonneg _).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have e : b * x ^ (n + 1 + 1) - y ^ (n + 1 + 1) * b = (b * x ^ (n + 1) - y ^ (n + 1) * b) * x + y ^ (n + 1) * (b * x - y * b) := by
      rw [pow_succ x (n + 1), pow_succ y (n + 1)]; noncomm_ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_))
    · rw [pow_succ q, ← mul_assoc]
      exact mul_le_mul ih hx (norm_nonneg _) (by positivity)
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((norm_pow_le' y n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hy _)) (norm_nonneg _)
variable [CompleteSpace E]
theorem ex_key (h2 : p ≠ 2) {x y : E} (b : E) (hx : ‖x‖ ≤ (p : ℝ)⁻¹) (hy : ‖y‖ ≤ (p : ℝ)⁻¹) :
    ‖b * exp x - exp y * b - (b * x - y * b)‖ ≤ (p : ℝ)⁻¹ * ‖b * x - y * b‖ := by
  have p1 := ex_p1 (p := p)
  have h := ((expSeries_hasSum_exp_of_mem_ball' x (ex_ball h2 hx)).mul_left b).sub ((expSeries_hasSum_exp_of_mem_ball' y (ex_ball h2 hy)).mul_right b)
  have h' := (hasSum_nat_add_iff' 2).2 h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, mul_one, one_mul,
    sub_self, zero_add] at h'
  rw [← h'.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_smul, ex_fac]
  have v := ex_val h2 (n := n + 2) (by omega)
  have a : (p : ℝ) ^ padicValNat p (n + 2).factorial ≤ p ^ n := pow_le_pow_right₀ p1.le (by omega)
  refine (mul_le_mul a (ex_pow b hx hy (n + 1)) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_succ, inv_pow]
  field_simp
theorem ex_iso (h2 : p ≠ 2) {x y : E} (b : E) (hx : ‖x‖ ≤ (p : ℝ)⁻¹) (hy : ‖y‖ ≤ (p : ℝ)⁻¹) : ‖b * exp x - exp y * b‖ = ‖b * x - y * b‖ := by
  have k := ex_key h2 b hx hy
  rcases (norm_nonneg (b * x - y * b)).eq_or_lt with z | z
  · rw [← z, mul_zero, norm_le_zero_iff, sub_eq_zero] at k
    rw [k]
  · have l := k.trans_lt (mul_lt_of_lt_one_left z (inv_lt_one_of_one_lt₀ (ex_p1 (p := p))))
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne
    rwa [sub_add_cancel, max_eq_right l.le] at this
theorem ex_onto (h2 : p ≠ 2) {u : E} (hu : ‖u - 1‖ ≤ (p : ℝ)⁻¹) : ∃ x, ‖x‖ ≤ (p : ℝ)⁻¹ ∧ exp x = u := by
  have p1 := ex_p1 (p := p)
  have q1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ p1
  have q0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  let f : E → E := fun x => x + (u - exp x)
  let s : Set E := Metric.closedBall 0 (p : ℝ)⁻¹
  have m : Set.MapsTo f s s := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx ⊢
    have a := ex_iso h2 1 (x := 0) (by simp) hx
    simp only [exp_zero, mul_one, mul_zero, zero_sub, norm_neg] at a
    have e : f x = x + ((u - 1) + (1 - exp x)) := by simp only [f]; abel
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu (a.le.trans hx))))
  have c : ContractingWith ⟨(p : ℝ)⁻¹, q0⟩ (m.restrict f s s) := by
    refine ⟨q1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have a := ex_key h2 1 (mem_closedBall_zero_iff.1 y.2) (mem_closedBall_zero_iff.1 x.2)
    simp only [one_mul, mul_one] at a
    rw [dist_comm x y, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    refine le_of_eq_of_le (congrArg _ ?_) a
    change x.1 + (u - exp x.1) - (y.1 + (u - exp y.1)) = _
    abel
  obtain ⟨x, hx, fx, -⟩ := c.exists_fixedPoint' Metric.isClosed_closedBall.isComplete m (x := 0) (Metric.mem_closedBall_self q0) (edist_ne_top _ _)
  refine ⟨x, mem_closedBall_zero_iff.1 hx, ?_⟩
  have : x + (u - exp x) = x := fx
  rw [add_eq_left, sub_eq_zero] at this
  exact this.symm
end
theorem ex_holds₂ : PadicExponential := fun _ _ _ _ _ _ _ h2 _ => ⟨fun x _ hx hy => ⟨expSeries_hasSum_exp_of_mem_ball' x (ex_ball h2 hx), by simpa only [one_mul, mul_one] using ex_iso h2 1 hx hy,
  fun c => exp_add_of_commute_of_mem_ball c (ex_ball h2 hx) (ex_ball h2 hy)⟩, fun _ hu => ex_onto h2 hu⟩
theorem ey_holds₂ : ExponentialIntertwiners := fun p _ E _ _ _ _ h2 _ x hx => ⟨fun _ b hy => ex_iso h2 b hx hy, fun E' _ _ _ _ _ f hf => by
  rw [exp_eq_tsum ℚ_[p] (𝔸 := E')]
  refine ((expSeries_hasSum_exp_of_mem_ball' x (ex_ball h2 hx)).map f hf).tsum_eq.symm.trans ?_
  simp only [Function.comp_def, map_inv_natCast_smul f ℚ_[p] ℚ_[p], map_pow]⟩
theorem ex_member (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) : ‖exp (p : ℚ_[p]) - 1‖ = (p : ℝ)⁻¹ := by
  have := ((ex_holds₂ p ℚ_[p] h2 norm_one.le).1 p 0 Padic.norm_p.le (by simp)).2.1
  rwa [exp_zero, sub_zero, Padic.norm_p] at this
end ProPGrothendieck.SenTheoryCharts

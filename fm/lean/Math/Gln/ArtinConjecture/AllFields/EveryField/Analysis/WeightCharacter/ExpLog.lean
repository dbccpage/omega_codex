import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Logarithm
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Logarithm
noncomputable section
open scoped Nat
namespace ArtinAllFields.EF.An.WeightCharacter
open ArtinSoluble ArtinSoluble.L NormedSpace Filter Topology
open ArtinSoluble.P (padicLogarithm)
variable {p : ℕ} [P : Fact p.Prime] {x y u w : ℂ_[p]}

theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := Pow.norm_p p _
theorem p_ne : (p : ℂ_[p]) ≠ 0 := mod_cast P.out.ne_zero
variable (p) in
theorem one_lt_sqrt : 1 < √(p : ℝ) := Real.lt_sqrt_of_sq_lt (mod_cast P.out.one_lt)
omit P in
theorem inv_eq : (p : ℝ)⁻¹ = (√(p : ℝ))⁻¹ ^ 2 := by simp
variable (p) in
theorem summable_sqrt : Summable fun k : ℕ => (√(p : ℝ))⁻¹ ^ k :=
  summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (one_lt_sqrt p))
theorem sqrt_pow_le (k : ℕ) : (√(p : ℝ))⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_lt_sqrt p).le)
theorem hasLog (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹) : HasLog p u := .of_lt p (h.trans_lt (Pow.inv_p_lt p))
theorem mul_le {r : ℝ} (hw : ‖w‖ ≤ 1) (h : ‖y‖ ≤ r) : ‖w * y‖ ≤ r := by simpa using norm_mul_le_of_le hw h

theorem norm_desc (hw : ‖w‖ ≤ 1) (k : ℕ) : ‖(descPochhammer ℂ_[p] k).eval w‖ ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [descPochhammer_succ_eval]; exact mul_le ih (Pow.sub_le hw (IsUltrametricDist.norm_natCast_le_one _ k) rfl)

variable (hp : 2 < p)
include hp

theorem inv_factorial (k : ℕ) : ‖((k + 1)! : ℂ_[p])‖⁻¹ ≤ √(p : ℝ) ^ k := by
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p k.succ_ne_zero
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (mod_cast Nat.factorial_ne_zero _),
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  refine le_trans ?_ (pow_le_pow_right₀ (one_lt_sqrt p).le ((Nat.mul_le_mul_right _ (show 2 ≤ p - 1 by omega)).trans (Nat.le_of_lt_succ h)))
  simp [pow_mul]

theorem norm_term (h : ‖y‖ ≤ (p : ℝ)⁻¹) (k : ℕ) : ‖y ^ k / (k + 1)!‖ ≤ (√(p : ℝ))⁻¹ ^ k := by
  have := one_lt_sqrt p
  rw [inv_eq] at h
  grw [norm_div, div_eq_mul_inv, inv_factorial hp, norm_pow, h, ← mul_pow]
  exact le_of_eq (by congr 1; field_simp)

theorem norm_term' (h : ‖y‖ ≤ (p : ℝ)⁻¹) (k : ℕ) : ‖y ^ k / (k)!‖ ≤ (√(p : ℝ))⁻¹ ^ k := by
  refine le_of_eq_of_le (congrArg _ ?_) (mul_le (IsUltrametricDist.norm_natCast_le_one _ (k + 1)) (norm_term hp h k))
  rw [Nat.factorial_succ, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ (mod_cast k.succ_ne_zero)]

theorem mem_radius (h : ‖y‖ ≤ (p : ℝ)⁻¹) : y ∈ Metric.eball 0 (expSeries ℂ_[p] ℂ_[p]).radius := by
  have one := one_lt_sqrt p
  have lt : ‖y‖ < (√(p : ℝ))⁻¹ := (h.trans_eq inv_eq).trans_lt (pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ one) one_lt_two)
  refine lt_of_lt_of_le (by rw [edist_lt_coe, nndist_zero_right]; exact lt)
    ((expSeries ℂ_[p] ℂ_[p]).le_radius_of_bound (r := NNReal.mk (√(p : ℝ))⁻¹ (by positivity)) 1 fun n => ?_)
  have : ‖(n ! : ℂ_[p])‖⁻¹ ≤ √(p : ℝ) ^ n := by
    obtain _ | n := n
    exacts [by simp, (inv_factorial hp n).trans (pow_le_pow_right₀ one.le n.le_succ)]
  rw [expSeries, norm_smul, norm_inv, ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one, NNReal.coe_mk, inv_pow]
  exact mul_inv_le_one_of_le₀ this (by positivity)

theorem hasSum_exp (h : ‖y‖ ≤ (p : ℝ)⁻¹) : HasSum (fun k => y ^ k / k !) (exp y) :=
  expSeries_div_hasSum_exp_of_mem_ball ℂ_[p] y (mem_radius hp h)

theorem exp_add (h : ‖x‖ ≤ (p : ℝ)⁻¹) (k : ‖y‖ ≤ (p : ℝ)⁻¹) : exp (x + y) = exp x * exp y :=
  exp_add_of_mem_ball (mem_radius hp h) (mem_radius hp k)

theorem exp_nat (h : ‖y‖ ≤ (p : ℝ)⁻¹) (n : ℕ) : exp (n * y) = exp y ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_one_mul, exp_add hp (mul_le (IsUltrametricDist.norm_natCast_le_one _ n) h) h, ih, pow_succ]

theorem exp_eq (h : ‖y‖ ≤ (p : ℝ)⁻¹) : exp y = 1 + y * ∑' k, y ^ k / (k + 1)! := by
  rw [← (hasSum_exp hp h).tsum_eq, (hasSum_exp hp h).summable.tsum_eq_zero_add, ← tsum_mul_left]
  simp [pow_succ', mul_div_assoc]

theorem norm_exp (h : ‖y‖ ≤ (p : ℝ)⁻¹) : ‖exp y - 1‖ ≤ ‖y‖ := by
  rw [exp_eq hp h, add_sub_cancel_left, mul_comm]
  exact mul_le (IsUltrametricDist.norm_tsum_le_of_forall_le fun k => (norm_term hp h k).trans (sqrt_pow_le k)) le_rfl

theorem norm_log (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹) : ‖padicLogarithm u‖ = ‖u - 1‖ :=
  C.Rec.MultiplicativeGroup.norm_padicLog_eq (h.trans (by rw [one_div]; exact inv_anti₀ three_pos (mod_cast hp)))

theorem log_exp (h : ‖y‖ ≤ (p : ℝ)⁻¹) : padicLogarithm (exp y) = y := by
  have := HasLog.algebraLog_exp (p := p) (y := p * y) (by
    rw [norm_mul, norm_p]; exact mul_lt_of_lt_one_right (Pow.inv_p_pos p) (h.trans_lt (Pow.inv_p_lt p)))
  rw [algebraLog_eq_padicLog, exp_nat hp h, (hasLog ((norm_exp hp h).trans h)).padicLog_pow] at this
  exact mul_left_cancel₀ p_ne this

theorem exp_log (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹) : exp (padicLogarithm u) = u := by
  have a := (norm_log hp h).trans_le h
  have b := (norm_exp hp a).trans a
  have := norm_log hp (Pow.mul_sub_one_le (Pow.inv_p_lt p).le b ((Pow.inv_sub_one (h.trans_lt (Pow.inv_p_lt p))).trans_le h))
  rw [← div_eq_mul_inv, (hasLog b).padicLog_div (hasLog h), log_exp hp a, sub_self, norm_zero] at this
  exact eq_of_div_eq_one (sub_eq_zero.1 (norm_eq_zero.1 this.symm))

theorem norm_binom (hw : ‖w‖ ≤ 1) (h : ‖u‖ ≤ (p : ℝ)⁻¹) (k : ℕ) : ‖(descPochhammer ℂ_[p] k).eval w / k ! * u ^ k‖ ≤ (√(p : ℝ))⁻¹ ^ k := by
  rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le (norm_desc hw k) (norm_term' hp h k)

theorem hasSum_binom (hw : ‖w‖ ≤ 1) (h : ‖u‖ ≤ (p : ℝ)⁻¹) :
    HasSum (fun k => (descPochhammer ℂ_[p] k).eval w / k ! * u ^ k) (exp (w * padicLogarithm (1 + u))) := by
  have S {w : ℂ_[p]} (hw : ‖w‖ ≤ 1) := (summable_sqrt p).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_binom hp hw h)
  let B (w : ℂ_[p]) := ∑' k, (descPochhammer ℂ_[p] k).eval w / k ! * u ^ k
  let G (w : ℂ_[p]) := ∑' k, (descPochhammer ℂ_[p] k).eval (w - 1) * (u ^ k / (k + 1)!)
  have bd (k) {w : ℂ_[p]} (hw : ‖w‖ ≤ 1) := mul_le (norm_desc (Pow.sub_le hw norm_one.le rfl) k) (norm_term hp h k)
  have eq {w} (hw : ‖w‖ ≤ 1) : B w = 1 + w * (G w * u) := by
    simp only [B, G]
    rw [(S hw).of_norm.tsum_eq_zero_add, ← tsum_mul_right, ← tsum_mul_left]
    exact congrArg₂ _ (by simp) (tsum_congr fun k => by simp [descPochhammer_succ_left]; ring)
  have ch (w : ℂ_[p]) (k) : (descPochhammer ℂ_[p] k).eval w / k ! = Ring.choose w k := by
    rw [Ring.choose_eq_smul, smul_eq_mul, inv_mul_eq_div, ← Polynomial.aeval_eq_smeval, ← Polynomial.eval_map_algebraMap, descPochhammer_map]
  have add {x y} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : B (x + y) = B x * B y := by
    refine .trans (tsum_congr fun k => ?_) (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (S hx) (S hy)).symm
    simp only [ch]
    rw [Ring.add_choose_eq _ (.all _ _), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i m => by rw [← show i.1 + i.2 = k by simpa using m]; ring
  have ct : ContinuousAt G 0 := (continuousOn_tsum (s := Metric.closedBall 0 1) (fun k => by fun_prop) (summable_sqrt p)
    fun k w m => bd k (mem_closedBall_zero_iff.1 m)).continuousAt (Metric.closedBall_mem_nhds _ one_pos)
  have log {w} (hw : ‖w‖ ≤ 1) : padicLogarithm (B w) = w * (G 0 * u) := by
    have le (n : ℕ) := mul_le (IsUltrametricDist.norm_natCast_le_one _ n) hw
    have pow (n : ℕ) : B w ^ n = B (n * w) := by
      induction n with
      | zero => simp [eq]
      | succ n ih => rw [Nat.cast_succ, add_one_mul, add (le n) hw, ← ih, pow_succ]
    refine (((ct.tendsto.comp (zero_mul w ▸ C.Rec.MultiplicativeGroup.tendsto_factorial.mul_const w)).mul_const u).const_mul w |>.congr fun n => ?_).limUnder_eq
    rw [pow, eq (le _), eq_div_iff (mod_cast n.factorial_ne_zero), Function.comp_apply]; ring
  have one : B 1 = 1 + u := by
    rw [eq norm_one.le, show G 1 = 1 from (tsum_eq_single 0 fun k n => by simp [n]).trans (by simp)]; simp
  rw [← one, log norm_one.le, one_mul, ← log hw, exp_log hp]
  · exact (S hw).of_norm.hasSum
  rw [eq hw, add_sub_cancel_left]
  exact mul_le hw (mul_le (IsUltrametricDist.norm_tsum_le_of_forall_le fun k => (bd k hw).trans (sqrt_pow_le k)) h)

end ArtinAllFields.EF.An.WeightCharacter

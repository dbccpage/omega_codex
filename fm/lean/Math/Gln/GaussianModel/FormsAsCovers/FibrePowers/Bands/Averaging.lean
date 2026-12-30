import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.TestFunctions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
noncomputable section
namespace FormsAsCovers.Powers.Bands
open GaussianFoundations GaussianFoundations.Zeros Filter Topology Real
open Complex (I)
open scoped ContDiff
variable {Z : GaussianFoundations.Flow} {A B : Z → ℝ} {c M M' x t ε : ℝ} {h : ℕ → ℝ}

def slide (x : ℝ) : Module.End ℝ (Z → ℝ) := exp (-x / 2) • LinearMap.funLeft ℝ ℝ (· * Z.real (-x))

theorem slide_apply (z : Z) : slide x A z = exp (-x / 2) * A (z * Z.real (-x)) := rfl
theorem slide_eq : slide x A = exp (-x / 2) • shift (Z.real x) A := by ext; simp [slide_apply, shift, Z.real_neg]

def spread (x : ℝ) : Module.End ℝ (Z → ℝ) := (2⁻¹ : ℝ) • (slide x + slide (-x))

theorem spread_eq : spread x A = (2⁻¹ : ℝ) • (slide x A + slide (-x) A) := rfl

def spreads (h : ℕ → ℝ) : ℕ → Module.End ℝ (Z → ℝ)
  | 0 => 1
  | n + 1 => spreads h n * spread (h n)

theorem spread_slide (y) : spread y (slide x A) = slide x (spread y A) := by
  ext z; simp only [spread_eq, slide_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_assoc z, Z.real_comm (-x)]; ring

theorem slide_mem (a : A ∈ flowTestFunctions Z) (x) : slide x A ∈ flowTestFunctions Z := slide_eq (A := A) ▸ Submodule.smul_mem _ _ (flowTestFunctions.shift a _)
theorem spread_mem (a : A ∈ flowTestFunctions Z) (x) : spread x A ∈ flowTestFunctions Z := Submodule.smul_mem _ _ (add_mem (slide_mem a _) (slide_mem a _))

theorem spreads_induction {P : (Z → ℝ) → Prop} (step : ∀ A x, P A → P (spread x A)) (h n) : ∀ {A}, P A → P (spreads h n A) := by
  induction n with
  | zero => exact id
  | succ n k => exact fun a => k (step _ _ a)

theorem spreads_mem (a : A ∈ flowTestFunctions Z) (h n) : spreads h n A ∈ flowTestFunctions Z := spreads_induction (P := (· ∈ flowTestFunctions Z)) (fun _ _ a => spread_mem a _) h n a
theorem slide_nonneg (a : 0 ≤ A) (x) : 0 ≤ slide x A := fun _ => mul_nonneg (exp_pos _).le (a _)
theorem spreads_nonneg (a : 0 ≤ A) (h n) : 0 ≤ spreads h n A :=
  spreads_induction (P := (0 ≤ ·)) (fun A _ a => spread_eq (A := A) ▸ smul_nonneg (by norm_num) (add_nonneg (slide_nonneg a _) (slide_nonneg a _))) h n a

theorem hat_slide (a : A ∈ flowTestFunctions Z) (σ : URep Z) : σ.hat (1 / 2 + t * I) (slide x A) = Complex.exp ((t * x : ℝ) * I) • σ.hat (1 / 2 + t * I) A := by
  rw [slide_eq, σ.hat_smul, σ.hat_shift _ (flowTestFunctions.isBdd a), σ.real, mul_one, ← smul_assoc, Z.pos_real, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem hat_spreads (a : A ∈ flowTestFunctions Z) (σ : URep Z) (n) :
    σ.hat (1 / 2 + t * I) (spreads h n A) = (∏ k ∈ .range n, cos (t * h k)) • σ.hat (1 / 2 + t * I) A := by
  induction n generalizing A with
  | zero => simp [spreads]
  | succ n k =>
    rw [spreads, Module.End.mul_apply, k (spread_mem a _), Finset.prod_range_succ, mul_smul, spread_eq, σ.hat_smul,
      σ.hat_add _ (flowTestFunctions.isBdd (slide_mem a _)) (flowTestFunctions.isBdd (slide_mem a _)), hat_slide a, hat_slide a]
    congr 1; ext i j; simp [Complex.cos]; ring

def Bound (c M : ℝ) (A : Z → ℝ) : Prop := ∀ z, |A z| ≤ M * exp ((c - 1 / 2) * Z.pos z)

def Inside (r : ℝ) (A : Z → ℝ) : Prop := ∀ z, r < |Z.pos z| → A z = 0

theorem exists_inside (k : HasCompactSupport A) : ∃ r, Inside r A :=
  (k.exists_bound_of_continuousOn Z.continuous_pos.continuousOn).imp fun _ b z l => image_eq_zero_of_notMem_tsupport fun m => (b z m).not_gt l

theorem Inside.spread {r} (k : Inside r A) (l : |x| ≤ 1) : Inside (r + 1) (spread x A - A) := fun z m => by
  have e {x} (l : |x| ≤ 1) : A (z * Z.real (-x)) = 0 := k _ (by
    rw [Z.pos_mul, Z.pos_real, ← sub_eq_add_neg]; linarith [abs_sub_abs_le_abs_sub (Z.pos z) x])
  simp only [spread_eq, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, slide_apply, e l, e ((abs_neg x).trans_le l), k z (by linarith)]; simp

namespace Bound
theorem mono (a : Bound c M A) (l : M ≤ M') : Bound c M' A := fun z => (a z).trans (by gcongr)
theorem nonneg (a : Bound c M A) : 0 ≤ M := by simpa using (abs_nonneg _).trans (a 1)
theorem add (a : Bound c M A) (b : Bound c M' B) : Bound c (M + M') (A + B) := fun z => (abs_add_le ..).trans (by linarith [a z, b z])
theorem smul (a : Bound c M A) (t : ℝ) : Bound c (|t| * M) (t • A) := fun z => by
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (a z) (abs_nonneg t)

theorem slide (a : Bound c M A) (x) : Bound c (exp (-(c * x)) * M) (slide x A) := fun z => by
  grw [slide_apply, abs_mul, abs_exp, a _, Z.pos_mul, Z.pos_real, mul_left_comm, mul_comm _ M, mul_assoc, ← exp_add, ← exp_add]
  apply le_of_eq; congr 2; ring

theorem spreads (a : Bound c M A) (h n) : Bound c (exp (c ^ 2 / 2 * ∑ k ∈ .range n, h k ^ 2) * M) (spreads h n A) := by
  induction n generalizing A M with
  | zero => simpa [Bands.spreads] using a
  | succ n k =>
    refine (k (((a.slide (h n)).add (a.slide (-h n))).smul 2⁻¹)).mono ?_
    have l := mul_le_mul_of_nonneg_right (cosh_le_exp_half_sq (c * h n)) a.nonneg
    rw [cosh_eq, show (c * h n) ^ 2 / 2 = c ^ 2 / 2 * h n ^ 2 by ring] at l
    rw [Finset.sum_range_succ, mul_add (c ^ 2 / 2), exp_add, mul_assoc, abs_of_pos (by norm_num), mul_neg, neg_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

theorem inside {r} (a : Bound 0 M A) (k : Inside r A) (c) : Bound c (exp (|c| * r) * M) A := fun z => by
  have := a.nonneg
  obtain l | l := lt_or_ge r |Z.pos z|
  · rw [k z l, abs_zero]; positivity
  refine (a z).trans ?_
  rw [mul_comm _ M, mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [neg_abs_le (c * Z.pos z), abs_mul c (Z.pos z), mul_le_mul_of_nonneg_left l (abs_nonneg c)])) this

theorem sum {r} (a : Bound 0 M A) (k : Inside r A) (l : 2 * r < |x|) (n : ℕ) : Bound 0 M (∑ j ∈ .range n, Bands.slide (j * x) A) := fun z => by
  have near {j : ℕ} (e : Bands.slide (j * x) A z ≠ 0) : |Z.pos z - j * x| ≤ r :=
    not_lt.1 fun l => right_ne_zero_of_mul e (k _ (by rwa [Z.pos_mul, Z.pos_real]))
  rw [Finset.sum_apply]
  by_cases! e : ∀ j ∈ Finset.range n, Bands.slide (j * x) A z = 0
  · rw [Finset.sum_eq_zero e, abs_zero]; exact mul_nonneg a.nonneg (exp_pos _).le
  obtain ⟨j, m, e⟩ := e
  rw [Finset.sum_eq_single_of_mem j m fun i _ ne => by_contra fun e' => ?_]
  · simpa using a.slide (j * x) z
  have d := abs_sub (Z.pos z - j * x) (Z.pos z - i * x)
  rw [sub_sub_sub_cancel_left, ← sub_mul, abs_mul] at d
  have one : 1 ≤ |(i - j : ℝ)| := by simpa using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs (sub_ne_zero.2 (Int.ofNat_inj.not.2 ne)))
  linarith [near e, near e', le_mul_of_one_le_left (abs_nonneg x) one]
end Bound

theorem exists_bound (a : Continuous A) (k : HasCompactSupport A) : ∃ M, Bound 0 M A := by
  refine ((k.mul_right (f' := fun z => exp (Z.pos z / 2))).exists_bound_of_continuous (a.mul (by fun_prop))).imp fun M b z => ?_
  rw [show (0 - 1 / 2) * Z.pos z = -(Z.pos z / 2) by ring, exp_neg, le_mul_inv_iff₀ (exp_pos _)]; simpa using b z

def Curved (c M : ℝ) (A : Z → ℝ) : Prop := ∀ x, |x| ≤ 1 → Bound c (M * x ^ 2) (spread x A - A)

theorem Curved.nonneg (a : Curved c M A) : 0 ≤ M := by simpa using (a 1 (by simp)).nonneg

theorem exists_second {f : ℝ → ℝ} (d : ContDiff ℝ ∞ f) (k : HasCompactSupport f) : ∃ K ≥ 0, ∀ ξ x, |f (ξ + x) - f ξ - (f ξ - f (ξ - x))| ≤ K * x ^ 2 := by
  obtain ⟨d, d'⟩ := contDiff_infty_iff_deriv.1 d
  obtain ⟨K, l⟩ := d'.lipschitzWith_of_hasCompactSupport k.deriv (by simp)
  refine ⟨K, K.2, fun ξ x => ?_⟩
  simpa [mul_assoc, sq] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => f (u + x) - f u) (C := K * |x|) (x := ξ - x) (y := ξ)
    (fun u _ => (((d _).hasDerivAt.comp_add_const u x).sub (d u).hasDerivAt).hasDerivWithinAt) (fun u _ => by simpa using l.norm_sub_le (u + x) u) trivial trivial

theorem exists_curveThetaIntegral (a : A ∈ flowTestFunctions Z) (c) : ∃ M, Curved c M A := by
  obtain ⟨r, k⟩ := exists_inside (flowTestFunctions.compact a)
  suffices ∃ M, Curved 0 M A from this.elim fun M b => ⟨_, fun x l => ((b x l).inside (k.spread l) c).mono (mul_assoc ..).ge⟩
  clear k
  induction a using flowTestFunctions.induction with
  | add A B _ _ a b =>
    obtain ⟨M, a⟩ := a; obtain ⟨M', b⟩ := b
    exact ⟨M + M', fun x l => by rw [map_add, add_sub_add_comm, add_mul]; exact (a x l).add (b x l)⟩
  | gen φ p d k m =>
    obtain ⟨K, K0, b⟩ := exists_second (f := fun ξ => φ ξ * exp (ξ / 2)) (d.mul (by fun_prop)) k.mul_right
    obtain ⟨Q, q⟩ := Z.isCompact_ker.exists_bound_of_continuousOn (polys.continuous m).continuousOn
    refine ⟨K * Q / 2, fun x _ z => ?_⟩
    replace q : |(p z).re| ≤ Q := (Complex.abs_re_le_norm _).trans (by simpa only [Z.phase_apply, polys.real_mul m] using q _ (Z.pos_phase z))
    have e (y) : exp (y / 2) = exp ((Z.pos z + y) / 2) * exp ((0 - 1 / 2) * Z.pos z) := by rw [← exp_add]; congr 1; ring
    have e₀ := e 0
    rw [zero_div, exp_zero, add_zero] at e₀
    have l := mul_le_mul_of_nonneg_right (mul_le_mul (b (Z.pos z) x) q (abs_nonneg _) (by positivity)) (abs_nonneg (exp ((0 - 1 / 2) * Z.pos z) / 2))
    rw [← abs_mul, ← abs_mul, abs_of_pos (half_pos (exp_pos _))] at l
    refine le_trans (le_of_eq (congrArg _ ?_)) (l.trans_eq (by ring))
    simp only [spread_eq, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, slide_apply, smul_eq_mul, Z.pos_mul, Z.pos_real, neg_neg]
    simp only [← Z.real_comm _ z, polys.real_mul m]
    rw [e x, e (-x), ← sub_eq_add_neg]; linear_combination -(φ (Z.pos z) * (p z).re) * e₀

theorem exists_limit (s : Summable (h · ^ 2)) (one : ∑' n, h n ^ 2 ≤ 1) (a : A ∈ flowTestFunctions Z) : ∃ θ : Z → ℝ, Continuous θ ∧
    (∀ z, Tendsto (spreads h · A z) atTop (𝓝 (θ z))) ∧ ∀ {c M}, Curved c M A → ∀ n, Bound c (exp (c ^ 2 / 2) * M * ∑' k, h (k + n) ^ 2) (θ - spreads h n A) := by
  let D n := spreads h (n + 1) A - spreads h n A
  have b {c M} (k : Curved c M A) (n z) : ‖D n z‖ ≤ exp (c ^ 2 / 2) * M * h n ^ 2 * exp ((c - 1 / 2) * Z.pos z) := by
    have l := (k (h n) ((sq_le_one_iff_abs_le_one _).1 ((s.le_tsum n fun _ _ => sq_nonneg _).trans one))).spreads h n
    rw [map_sub] at l
    refine l.mono ?_ z
    have := k.nonneg
    grw [(s.sum_le_tsum _ fun _ _ => sq_nonneg _).trans one, mul_one, mul_assoc]
  obtain ⟨M, k⟩ := exists_curveThetaIntegral a (1 / 2)
  have u (n z) : ‖D n z‖ ≤ exp ((1 / 2) ^ 2 / 2) * M * h n ^ 2 := by simpa using b k n z
  have sum (z) : Summable (D · z) := (s.mul_left _).of_norm_bounded (u · z)
  have e (n z) : spreads h n A z = A z + ∑ k ∈ .range n, D k z := by
    simp only [D, Pi.sub_apply]; rw [Finset.sum_range_sub (spreads h · A z)]; simp [spreads]
  refine ⟨fun z => A z + ∑' n, D n z, (flowTestFunctions.continuous a).add (continuous_tsum (fun n => flowTestFunctions.continuous (sub_mem (spreads_mem a _ _) (spreads_mem a _ _))) (s.mul_left _) u),
    fun z => by simpa only [e] using (sum z).hasSum.tendsto_sum_nat.const_add _, fun k n z => ?_⟩
  rw [Pi.sub_apply, e, ← (sum z).sum_add_tsum_nat_add n, add_sub_add_left_eq_sub, add_sub_cancel_left]
  exact tsum_of_norm_bounded ((((summable_nat_add_iff n).2 s).hasSum.mul_left _).mul_right _) fun j => b k (j + n) z

theorem exists_notch (a : A ∈ flowTestFunctions Z) (k : Curved 0 M A) (s : Finset ℝ) (p : 0 < ε) : ∃ B ∈ flowTestFunctions Z, Bound 0 ε (B - A) ∧ Curved 0 (M + ε) B ∧
    ∀ (σ : URep Z) (t : ℝ), t ∈ s ∨ σ.hat (1 / 2 + t * I) A = 0 → σ.hat (1 / 2 + t * I) B = 0 := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨A, a, fun z => by simp; positivity, fun x l => (k x l).mono (by gcongr; linarith), by simp⟩
  | cons u s _ ih =>
    obtain ⟨B, b, near, curveThetaIntegral, zero⟩ := ih (half_pos p)
    obtain ⟨r, inside⟩ := exists_inside (flowTestFunctions.compact b)
    obtain ⟨K, bound⟩ := exists_bound (flowTestFunctions.continuous b) (flowTestFunctions.compact b)
    obtain ⟨x, far, m, period⟩ : ∃ x, 2 * (r + 1) < |x| ∧ ∃ m : ℕ, u * x = m * (2 * π) := by
      obtain rfl | ne := eq_or_ne u 0
      · exact ⟨_, (lt_add_one _).trans_le (le_abs_self _), 0, by simp⟩
      obtain ⟨m, l⟩ := exists_lt_nsmul (show 0 < |2 * π / u| by positivity) (2 * (r + 1))
      exact ⟨m * (2 * π / u), by simpa using l, m, by field_simp⟩
    obtain ⟨n, pos, l₁, l₂⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat K).eventually_le_const (half_pos p)).and
      ((tendsto_const_div_atTop_nhds_zero_nat (M + ε / 2)).eventually_le_const (half_pos p)))).exists
    have w : ∑ j ∈ .range n, slide (j * x) B ∈ flowTestFunctions Z := sum_mem fun _ _ => slide_mem b _
    refine ⟨B + -(n : ℝ)⁻¹ • ∑ j ∈ .range n, slide (j * x) B, add_mem b (Submodule.smul_mem _ _ w), ?_, fun y l => ?_, fun σ t e => ?_⟩
    · rw [add_sub_right_comm]
      exact (near.add ((bound.sum inside (by linarith) n).smul _)).mono (by simp only [abs_neg, abs_inv, Nat.abs_cast, inv_mul_eq_div]; linarith)
    · convert ((curveThetaIntegral y l).add (((curveThetaIntegral y l).sum (inside.spread l) far n).smul (-(n : ℝ)⁻¹))).mono (M' := (M + ε) * y ^ 2) ?_ using 1
      · simp only [map_add, map_smul, map_sum, spread_slide, map_sub, Finset.sum_sub_distrib]; module
      · simp only [abs_neg, abs_inv, Nat.abs_cast, ← mul_assoc, inv_mul_eq_div]; linarith [mul_le_mul_of_nonneg_right l₂ (sq_nonneg y)]
    rw [σ.hat_add _ (flowTestFunctions.isBdd b) (flowTestFunctions.isBdd (Submodule.smul_mem _ _ w)), σ.hat_smul, σ.hat_sum _ fun _ _ => flowTestFunctions.isBdd (slide_mem b _)]
    simp only [hat_slide b]
    rw [Finset.mem_cons, or_assoc] at e
    obtain rfl | e := e
    · have (j : ℕ) : Complex.exp ((t * (j * x) : ℝ) * I) = 1 := by
        rw [mul_left_comm, period, ← Complex.exp_nat_mul_two_pi_mul_I (j * m)]; congr 1; push_cast; ring
      simp only [this, one_smul, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, neg_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 pos.ne' : (n : ℝ) ≠ 0),
        add_neg_cancel]
    · rw [zero σ t e]; simp

theorem exists_comb (a : A ∈ flowTestFunctions Z) (p : 0 ≤ A) (s : Finset ℝ) : ∃ B ∈ flowTestFunctions Z, A ≤ B ∧
    ∀ (σ : URep Z) (t : ℝ), t ∈ s ∧ t ≠ 0 ∨ σ.hat (1 / 2 + t * I) A = 0 → σ.hat (1 / 2 + t * I) B = 0 := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨A, a, le_rfl, by simp⟩
  | cons u s _ ih =>
    obtain ⟨B, b, l, zero⟩ := ih
    refine ⟨_, add_mem b (slide_mem b (π / u)), le_add_of_le_of_nonneg l (slide_nonneg (p.trans l) _), fun σ t e => ?_⟩
    rw [σ.hat_add _ (flowTestFunctions.isBdd b) (flowTestFunctions.isBdd (slide_mem b _)), hat_slide b]
    rw [Finset.mem_cons, or_and_right, or_assoc] at e
    obtain ⟨rfl, ne⟩ | e := e
    · simp [mul_div_cancel₀ _ ne]
    · rw [zero σ t e]; simp
end FormsAsCovers.Powers.Bands

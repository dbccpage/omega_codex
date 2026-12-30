import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.EvenFourierTransform
import Gln.GaussianModel.AllRanks.Chain.Defs

noncomputable section
namespace FormsAsCovers.Summit.Boundary.Theta
open Grand Grand.𝔸 Grand.Chain Real MeasureTheory
open FormsAsCovers.Graph.GraphBandOrders (isPair_gauss IsPair)
open scoped SchwartzMap Classical

variable {n N k : ℕ} {a m s : ℝ} {φ ψ : Test (Fin n) ℝ} {x : Fin n → 𝔸}

variable (n) in
def bell (a : ℝ) : Test (Fin n) ℝ := if h : 0 < a then .cell (isPair_gauss.dilate h).schwartz.choose 0 1 else 0

theorem bell_apply (h : 0 < a) (x) : bell n a x = if finite x ∈ lattice (Fin n) 1 then exp (-π * (a * ‖real x‖) ^ 2) else 0 := by
  rw [bell, dite_eq_left h, Test.cell_apply _ _ one_ne_zero, (isPair_gauss.dilate h).schwartz.choose_spec]
  simp [Graph.GraphBandOrders.gauss, norm_smul, abs_of_pos h]

theorem bell_zero (h : 0 < a) : bell n a 0 = 1 := by simp [bell_apply h]
theorem bell_nonneg (h : 0 < a) (x) : 0 ≤ bell n a x := by rw [bell_apply h]; positivity

theorem level_bell (h : 0 < a) : (bell n a).level ∣ 1 := Test.HasLevel.dvd ⟨one_ne_zero, by simp [bell_apply h], fun {x y} e m => by
  simp only [bell_apply h, e, ← (lattice (Fin n) 1).add_mem_cancel_left (y := finite y) (mod_cast m), sub_add_cancel]⟩

theorem mirror_bell (h : 0 < a) : Test.mirror (bell n a) = (a ^ n)⁻¹ • bell n a⁻¹ := by
  have p := (isPair_gauss (d := n)).dilate h
  ext x
  rw [Test.smul_apply, bell_apply (inv_pos.2 h), bell, dite_eq_left h, (p.congr (congrFun p.schwartz.choose_spec.symm) fun _ => rfl).mirror_apply]
  simp [Graph.GraphBandOrders.gauss, norm_smul, abs_of_pos h]

variable (n) in
def gaussianDifference : Test (Fin n) ℝ := bell n 2⁻¹ - bell n 1

@[simp] theorem gaussianDifference_zero : gaussianDifference n 0 = 0 := by simp [gaussianDifference, bell_zero]

theorem le_bell (h : 0 < a) (x) : 0 ≤ gaussianDifference n x ∧ bell n 1 x ≤ bell n a x + 2 * a ^ 2 * gaussianDifference n x := by
  simp only [gaussianDifference, Test.sub_apply, bell_apply h, bell_apply one_pos, bell_apply (inv_pos.2 two_pos)]
  split_ifs
  swap
  · simp
  have key (b : ℝ) : exp (-π * (1 * ‖real x‖) ^ 2) * ((1 - b ^ 2) * (π * ‖real x‖ ^ 2) + 1) ≤ exp (-π * (b * ‖real x‖) ^ 2) := by
    grw [add_one_le_exp, ← exp_add]; exact exp_le_exp.2 (le_of_eq (by ring))
  have pos : 0 ≤ exp (-π * (1 * ‖real x‖) ^ 2) * (π * ‖real x‖ ^ 2) := by positivity
  exact ⟨by linarith [key 2⁻¹], by linarith [key a, mul_le_mul_of_nonneg_left (key 2⁻¹) (sq_nonneg a), mul_nonneg (sq_nonneg a) pos]⟩

variable (n) in
def scaledGaussianDifference (N : ℕ) (m : ℝ) : Test (Fin n) ℝ := shrink N (bell n (N * m)⁻¹) - shrink (N : ℚ)⁻¹ (bell n N)

theorem shrink_bell {q : ℚ} (p : 0 < q) (h : 0 < a) (x) :
    shrink q (bell n a) x = if finite x ∈ lattice (Fin n) q⁻¹ then exp (-π * (a * q * ‖real x‖) ^ 2) else 0 := by
  rw [shrink_apply p.ne', bell_apply h]
  simp [map_rat_smul, smul_mem_lattice_iff p.ne', ← Rat.norm_cast_real, norm_smul, abs_of_pos (Rat.cast_pos (K := ℝ) |>.2 p), mul_assoc]

theorem le_scaledGaussianDifference (z : 0 < N) (two : 2 ≤ m) (x) : (if finite x ∈ lattice (Fin n) (N : ℚ)⁻¹ then exp (-π * (‖real x‖ / m) ^ 2) else 0) *
    (if finite x ∈ lattice (Fin n) N then min (‖real x‖ ^ 2) 1 else 1) ≤ 2 * scaledGaussianDifference n N m x := by
  have p : (0 : ℝ) < N := mod_cast z
  rw [scaledGaussianDifference, Test.sub_apply, shrink_bell (by positivity) (by positivity), shrink_bell (by positivity) p, inv_inv]
  push_cast
  rw [show (N * m)⁻¹ * N * ‖real x‖ = ‖real x‖ / m by field_simp, mul_inv_cancel₀ p.ne', one_mul]
  have pos := exp_pos (-π * (‖real x‖ / m) ^ 2)
  split_ifs with a b b
  · have l : exp (-π * ‖real x‖ ^ 2) * (‖real x‖ ^ 2 + 1) ≤ exp (-π * (‖real x‖ / m) ^ 2) := by
      grw [add_one_le_exp, ← exp_add, exp_le_exp]
      nlinarith [two_le_pi, sq_nonneg ‖real x‖, show (‖real x‖ / m) ^ 2 ≤ (‖real x‖ / 2) ^ 2 by gcongr]
    have := exp_pos (-π * ‖real x‖ ^ 2)
    obtain k | k := le_total (‖real x‖ ^ 2) 1
    · rw [min_eq_left k]; nlinarith [sq_nonneg ‖real x‖, mul_nonneg (mul_nonneg this.le (sq_nonneg ‖real x‖)) (sub_nonneg.2 k)]
    · rw [min_eq_right k]; nlinarith
  · linarith
  · exact (a (one_le_lattice z.ne' (lattice_le_one b))).elim
  · simp

theorem scaledGaussianDifference_nonneg (z : 0 < N) (two : 2 ≤ m) (x) : 0 ≤ scaledGaussianDifference n N m x := nonneg_of_mul_nonneg_right (le_trans (by positivity) (le_scaledGaussianDifference z two x)) two_pos

theorem scaledGaussianDifference_zero (z : 0 < N) (two : 2 ≤ m) : scaledGaussianDifference n N m 0 = 0 := by
  rw [scaledGaussianDifference, Test.sub_apply, shrink_bell (by positivity) (by positivity), shrink_bell (by positivity) (by positivity)]; simp

theorem even_le (f : 𝓢(Euc (Fin n), ℝ)) (z : f 0 = 0) (l : 2 ≤ k) (u) : (f u + f (-u)) / 2 ≤ Schwartz.size k f * ‖u‖ ^ 2 := by
  have second (v) : ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ Schwartz.size k f := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by simp))).trans (Schwartz.le_size f l v)
  have taylor (u) : ‖f u - f 0 - fderiv ℝ f 0 (u - 0)‖ ≤ Schwartz.size k f * ‖u‖ * ‖u - 0‖ :=
    (convex_closedBall 0 ‖u‖).norm_image_sub_le_of_norm_fderiv_le' (fun _ _ => f.differentiableAt) (fun v m =>
      (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun _ _ => (SchwartzMap.fderivCLM ℝ _ _ f).differentiableAt) (fun v _ => second v) trivial trivial).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 m) (Schwartz.size_nonneg ..))) (by simp) (by simp)
  have a := le_of_abs_le (taylor u)
  have b := le_of_abs_le (taylor (-u))
  simp only [sub_zero, z, map_neg, norm_neg] at a b
  linarith

def weight (k : ℕ) (S : ℝ) (M : ℕ) : ℝ := 2 * exp π * 2 ^ k * S / (M + 2) ^ k

theorem le_weight (lev : Test.HasLevel φ N) (z : φ 0 = 0) (l : 2 ≤ k) (x) :
    (φ x + φ (-x)) / 2 ≤ weight k (φ.seminorm k) ⌊‖real x‖⌋₊ * scaledGaussianDifference n N (⌊‖real x‖⌋₊ + 2) x := by
  have pS := φ.seminorm_nonneg k
  have two : (2 : ℝ) ≤ ⌊‖real x‖⌋₊ + 2 := by simp
  have le := le_scaledGaussianDifference lev.1.bot_lt two x
  unfold weight
  by_cases a : finite x ∈ lattice (Fin n) (N : ℚ)⁻¹
  swap
  · have := scaledGaussianDifference_nonneg lev.1.bot_lt two x
    rw [of_not_not (mt lev.support a), of_not_not (mt (lev.support (x := -x)) (by simpa using a)), add_zero, zero_div]; positivity
  have far : (φ x + φ (-x)) / 2 ≤ 2 ^ k * φ.seminorm k / (⌊‖real x‖⌋₊ + 2) ^ k := by
    have h (y) (e : ‖real y‖ = ‖real x‖) : φ y ≤ 2 ^ k * φ.seminorm k / (⌊‖real x‖⌋₊ + 2) ^ k := by
      grw [le_div_iff₀' (by positivity), ← φ.le_seminorm k y, e, ← mul_assoc, ← mul_pow, le_norm_self (φ y)]
      gcongr; linarith [Nat.floor_le (norm_nonneg (real x)), norm_nonneg (real x)]
    linarith [h x rfl, h (-x) (by simp)]
  have near : (φ x + φ (-x)) / 2 ≤ 2 ^ k * φ.seminorm k / (⌊‖real x‖⌋₊ + 2) ^ k * if finite x ∈ lattice (Fin n) N then min (‖real x‖ ^ 2) 1 else 1 := by
    split_ifs with b
    swap
    · rwa [mul_one]
    obtain k' | k' := le_or_gt 1 ‖real x‖
    · rwa [min_eq_right (one_le_pow₀ k'), mul_one]
    rw [Nat.floor_eq_zero.2 k', min_eq_left (pow_le_one₀ (norm_nonneg _) k'.le), lev.periodic (x := x) (y := vec (real x) 0) (by simp) (by simpa),
      lev.periodic (x := -x) (y := vec (-real x) 0) (by simp) (by simpa)]
    refine (even_le (φ.slice 0) z l _).trans ?_
    grw [φ.size_le_seminorm]; simp
  rw [ite_eq_left a] at le
  have big : exp (-π) ≤ exp (-π * (‖real x‖ / (⌊‖real x‖⌋₊ + 2)) ^ 2) := by
    rw [exp_le_exp, neg_mul, neg_le_neg_iff]
    exact mul_le_of_le_one_right pi_pos.le (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith [Nat.lt_floor_add_one ‖real x‖])))
  replace le := (mul_le_mul_of_nonneg_right big (by positivity)).trans le
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)] at le
  grw [near, le]; exact le_of_eq (by ring)

variable (c : Chain n)

theorem upto_le_upto (e : φ 0 = ψ 0) (l : ∀ x, φ x ≤ ψ x) (s) : c.upto s φ ≤ c.upto s ψ := by
  rw [← sub_nonneg, ← map_sub, c.upto_of_zero (by simp [e])]; exact integral_nonneg fun x => sub_nonneg.2 (l x)

theorem upto_nonneg (z : φ 0 = 0) (l : ∀ x, 0 ≤ φ x) (s) : 0 ≤ c.upto s φ := by simpa using upto_le_upto c (φ := 0) z.symm l s

theorem upto_mono (l : ∀ x, 0 ≤ φ x) : Monotone (c.upto · φ) := fun _ _ h => sub_nonneg.1 ((integral_nonneg l).trans (c.upto_sub h φ).ge)

theorem upto_le_tsum (lev : Test.HasLevel φ N) (z : φ 0 = 0) {a : ℕ → ℝ} (le : ∀ M, ∃ k ≥ 2, weight k (φ.seminorm k) M ≤ a M)
    (sum : Summable fun M => a M * c.upto s (scaledGaussianDifference n N (M + 2))) : c.upto s φ ≤ ∑' M, a M * c.upto s (scaledGaussianDifference n N (M + 2)) := by
  have two (M : ℕ) : (2 : ℝ) ≤ M + 2 := by simp
  have zero (M) := scaledGaussianDifference_zero (n := n) lev.1.bot_lt (two M)
  have pos (M) := scaledGaussianDifference_nonneg (n := n) lev.1.bot_lt (two M)
  have pa (M) : 0 ≤ a M := let ⟨k, _, l⟩ := le M; le_trans (by have := φ.seminorm_nonneg k; unfold weight; positivity) l
  have terms (M) := mul_nonneg (pa M) (upto_nonneg c (zero M) (pos M) s)
  have z' : Test.mirror (Test.mirror φ) 0 = 0 := by simpa
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg terms), ENNReal.ofReal_tsum_of_nonneg terms sum,
    c.upto_congr (φ := φ) (ψ := Test.mirror (Test.mirror φ)) (by ext; rw [Test.mirror_mirror, Test.mirror_neg, add_self_div_two]), c.upto_of_zero z',
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (c.fwd.integrable_early z' s)]
  refine ((ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le).trans <| (lintegral_mono fun x => ?_).trans_eq <|
    (lintegral_tsum (f := fun (M : ℕ) x => .ofReal (a M * scaledGaussianDifference n N (M + 2) x)) (by fun_prop)).trans (tsum_congr fun M => ?_)
  · obtain ⟨k, l, le⟩ := le ⌊‖real x‖⌋₊
    refine le_trans ?_ (ENNReal.le_tsum ⌊‖real x‖⌋₊)
    exact ENNReal.ofReal_le_ofReal ((Test.mirror_mirror φ x ▸ le_weight lev z l x).trans (mul_le_mul_of_nonneg_right le (pos ..)))
  rw [c.upto_of_zero (zero M), ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((c.fwd.integrable_early (zero M) s).const_mul _)
    (.of_forall fun x => mul_nonneg (pa M) (pos M x))]

end FormsAsCovers.Summit.Boundary.Theta

import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.GaussianCentralDifferences
import Gln.GaussianModel.AllRanks.EntryTimes.SmoothedBalls.ApproximateValues

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Real MeasureTheory Grand Grand.Entry Grand.𝔸 Filter Set
open Grand.BallForms (gauss)
open Matrix hiding vec
open scoped SchwartzMap

variable {n k : ℕ} (S : Stencil k) {c : Chain n} {w r τ : ℝ} {u : Fin n → 𝔸} {φ : Test (Fin n) ℝ}

variable (n) in
theorem exists_growth : ∃ C > 0, ∀ {c : Chain n} (B : Blurred c) {w τ r : ℝ}, 0 < w → spread c τ ≤ w →
    B.Apart τ 1 w 1 → τ ≤ r → c.mass 1 r (bump (round _ w) 1 0) ≤ C * exp ((r - τ) / c.z) ^ (n + n + 2) := by
  classical
  obtain ⟨C, hC, H⟩ := exists_share_le n (n + n + 2)
  refine ⟨max 1 (C * 2 ^ (n + n + 2)) * (2 * (2 / 1 + 1) ^ (n + n)), by positivity,
    fun {c} B w τ r hw sp ap hr => hasSum_le_of_sum_le (B.hasSum r _) fun s => ?_⟩
  have b := isBump_round (E := Euc (Fin n)) hw
  let p (t) := (exp (-τ / c.z) • B.root t, (2 * w)⁻¹ • real (B.atom t))
  have norm (t) : ‖p t‖ = max (B.size τ t) (‖real (B.atom t) - real (0 : Fin n → 𝔸)‖ / (2 * w)) := by
    simp [p, norm_smul, Blurred.size, abs_of_pos hw, div_eq_inv_mul]
  have le {t} (ne : t ≠ 0) (m : finite (B.atom t) ∈ lattice (Fin n) 1) : 1 ≤ ‖p t‖ := by
    rw [norm, le_max_iff, le_div_iff₀ (by positivity)]
    exact ap t ne (by simpa using m)
  have := sum_le_of_apart (s := {t ∈ s | finite (B.atom t) ∈ lattice (Fin n) 1}) (p := p) (d := n + n) 0
    (by simp [B.le]) one_pos fun t h t' h' ne => by
      simpa [p, smul_sub] using le (sub_ne_zero.2 ne)
        (by simpa using sub_mem (Finset.mem_filter.1 h).2 (Finset.mem_filter.1 h').2)
  have o : 1 ≤ exp ((r - τ) / c.z) := one_le_exp (div_nonneg (by linarith) c.z_nonneg)
  rw [← Finset.sum_filter_of_ne (p := fun t => finite (B.atom t) ∈ lattice (Fin n) 1)]
  · grw [← this, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun t h => ?_
    obtain rfl | ne := eq_or_ne t 0
    · rw [B.share_zero, smear_bump, show p 0 = 0 by simp [p]]
      grw [← o, ← le_max_left]
      simpa using b.mean_le_one id _
    have hl := le ne (Finset.mem_filter.1 h).2
    grw [le_abs_self (B.share ..), H B r t hw (b.lives 1 0) sp _ hl (norm t), ← le_max_right, sub_zero]
    generalize ‖p t‖ = l at hl
    calc _ ≤ C * (exp ((r - τ) / c.z) / ((1 + l) / 2)) ^ (n + n + 2) := by gcongr; linarith
      _ = _ := by simp only [div_pow]; field_simp
  · intro t _
    contrapose
    exact fun m => mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v =>
      by_contra fun z => m (by simpa using (b.lives 1 0).mem z)))

namespace Stencil

def diff (u : Fin n → 𝔸) (φ : Test (Fin n) ℝ) : Test (Fin n) ℝ :=
  φ - ∑ i, (S.c i / 2) • (Test.translate (S.m i • u) φ + Test.translate (-S.m i • u) φ)

def time (c : Chain n) (w : ℝ) (u : Fin n → 𝔸) : ℝ := ∑ i, S.c i * c.G (gap (round _ w) 1 (S.m i • u))

theorem mass_diff (hk : k ≠ 0) (hw : 0 < w) : c.mass 1 r (S.diff u (bump (round _ w) 1 0)) =
    ∑ i, S.c i * c.mass 1 r (gap (round _ w) 1 (S.m i • u)) := by
  simp only [diff, map_sub, map_sum, map_smul, map_add, ← bump_add, add_zero, neg_smul,
    mass_bump_neg (isBump_round hw), gap_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S.sum_eq hk,
    one_mul, smul_eq_mul]
  congr! 2; ring

theorem exp_double (p : 0 < c.z) (r : ℝ) : exp ((r + c.z * log 2 - r) / c.z) = 2 := by
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ p.ne', exp_log two_pos]

theorem mass_diff_atom (B : Blurred c) (pos : ∀ x, 0 ≤ φ x) {K : ℝ} (hK : 0 ≤ K) (t)
    (h : ∀ x, S.kernel (exp (-r / c.z) • B.root t) x ≤ K * bell ((2⁻¹ : ℝ) • x)) :
    c.mass 1 r (S.diff (B.atom t) φ) ≤ K * 2 ^ n * c.mass 1 (r + c.z * log 2) φ := by
  have e (r t) : exp (-π * B.size r t ^ 2) = bell (exp (-r / c.z) • B.root t) := by
    simp [bell, Blurred.size, norm_smul]
  simp only [diff, map_sub, map_sum, map_smul, map_add, ← map_zsmul B.atom, smul_eq_mul]
  refine hasSum_le (fun t' => ?_) ((B.hasSum r φ).sub (hasSum_sum fun i _ =>
    ((B.hasSum_translate r φ _).add (B.hasSum_translate r φ _)).mul_left _)) ((B.hasSum _ φ).mul_left _)
  have l := smear_le B.z_pos pos (r := r) (le_add_of_nonneg_right (by have := B.z_pos; positivity)) le_rfl (B.atom t')
  have half : exp (-(r + c.z * log 2) / c.z) = 2⁻¹ * exp (-r / c.z) := by
    nth_rw 2 [← exp_double B.z_pos r]; rw [← exp_neg, ← exp_add]; ring_nf
  convert mul_le_mul (h (exp (-r / c.z) • B.root t')) l (smear_nonneg pos _) (mul_nonneg hK (bell_pos _).le) using 1
  · simp only [Blurred.share, e, kernel, sub_mul, Finset.sum_mul, map_add, map_zsmul, smul_add,
      smul_comm (exp _) (_ : ℤ), Int.cast_smul_eq_zsmul, add_comm (exp _ • B.root t')]
    congr! 2; ring
  · rw [Blurred.share, e, half, mul_smul]; ring

theorem smear_eq {A : Matrix (Fin n) (Fin n) ℝ} (e : blur c r = Aᵀ * A) (s : ℝ) (φ : Test (Fin n) ℝ) (x) :
    smear c s φ x = ∫ y, bell y * φ (x + vec (toEuclideanLin Aᵀ (exp ((s - r) / c.z) • y)) 0) := by
  rw [smear, integral_blur (by fun_prop) s r, e, integral_gram _ (by fun_prop), integral_gauss_one]
  simp [bell]

theorem mass_diff_axis (B : Blurred c) (pos : ∀ x, 0 ≤ φ x) {K : ℝ} (hK : 0 ≤ K)
    {A : Matrix (Fin n) (Fin n) ℝ} (e : blur c r = Aᵀ * A) (y)
    (h : ∀ x, S.kernel y x ≤ K * bell ((2⁻¹ : ℝ) • x)) :
    c.mass 1 r (S.diff (vec (toEuclideanLin Aᵀ y) 0) φ) ≤ K * 2 ^ n * c.mass 1 (r + c.z * log 2) φ := by
  simp only [diff, map_sub, map_sum, map_smul, map_add, smul_eq_mul]
  refine hasSum_le (fun t => ?_) ((B.hasSum r φ).sub (hasSum_sum fun i _ =>
    ((B.hasSum r _).add (B.hasSum r _)).mul_left _)) ((B.hasSum _ φ).mul_left _)
  let F (x : Euc (Fin n)) := φ (B.atom t + vec (toEuclideanLin Aᵀ x) 0)
  have cF : Continuous F := by
    have := (toEuclideanLin Aᵀ).continuous_of_finiteDimensional; fun_prop
  have I {g : Euc (Fin n) → ℝ} (i : Integrable g) : Integrable fun x => g x * F x :=
    i.mul_bdd cF.aestronglyMeasurable (.of_forall fun _ => φ.norm_le_seminorm 0 _)
  have ib : Integrable (bell (j := n)) := integrable_bell pi_pos
  have shift (m : ℤ) : smear c r (Test.translate (m • vec (toEuclideanLin Aᵀ y) 0) φ) (B.atom t) =
      ∫ x, bell (x + m • y) * F x := by
    rw [smear_eq e, ← integral_add_right_eq_self _ (m • y)]
    congr with x
    simp only [F, Test.translate_apply]
    congr 2
    apply ext_parts <;> simp only [map_add, map_sub, map_zsmul, real_vec, finite_vec] <;> simp [← add_assoc]
  have two : 2 ^ n * smear c (r + c.z * log 2) φ (B.atom t) = ∫ x, bell ((2⁻¹ : ℝ) • x) * F x := by
    have := Measure.integral_comp_inv_smul_of_nonneg volume (fun x => bell x * F ((2 : ℝ) • x)) two_pos.le
    rw [smear_eq e, exp_double B.z_pos]
    simpa [F] using this.symm
  have J (i) : Integrable fun x => S.c i / 2 * (bell (x + S.m i • y) * F x + bell (x + -S.m i • y) * F x) :=
    ((I (ib.comp_add_right _)).add (I (ib.comp_add_right _))).const_mul _
  have main : smear c r φ (B.atom t) - ∑ i, S.c i / 2 *
      ((∫ x, bell (x + S.m i • y) * F x) + ∫ x, bell (x + -S.m i • y) * F x) ≤
        K * (2 ^ n * smear c (r + c.z * log 2) φ (B.atom t)) := by
    rw [two, show smear c r φ (B.atom t) = ∫ x, bell x * F x by simpa using smear_eq e r φ _]
    simp only [← integral_add (I (ib.comp_add_right _)) (I (ib.comp_add_right _)), ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => J i, ← integral_sub (I ib) (integrable_finsetSum _ fun i _ => J i)]
    refine integral_mono ((I ib).sub (integrable_finsetSum _ fun i _ => J i))
      ((I (ib.comp_smul (by norm_num))).const_mul K) fun x => ?_
    convert mul_le_mul_of_nonneg_right (h x) (show 0 ≤ F x from pos _) using 1
    · simp only [kernel, sub_mul, Finset.sum_mul, Int.cast_smul_eq_zsmul]
      congr! 2; ring
    · ring
  have l : exp (-π * B.size r t ^ 2) ≤ exp (-π * B.size (r + c.z * log 2) t ^ 2) := by
    rw [B.size_eq r (r + c.z * log 2), exp_double B.z_pos, exp_le_exp]
    nlinarith [mul_nonneg pi_pos.le (sq_nonneg (B.size (r + c.z * log 2) t))]
  have := smear_nonneg (c := c) (r := r + c.z * log 2) pos (B.atom t)
  convert (mul_le_mul_of_nonneg_left main (exp_nonneg _)).trans (mul_le_mul_of_nonneg_right l (by positivity)) using 1
  · simp only [Blurred.share, shift, mul_sub, Finset.mul_sum]
    congr! 2; ring
  · simp only [Blurred.share]; ring

end Stencil

inductive Enters (B : Blurred c) (L τ : ℝ) : (Fin n → 𝔸) → Prop
  | atom {t} : B.size τ t ≤ L → Enters B L τ (B.atom t)
  | axis {A : Matrix (Fin n) (Fin n) ℝ} {y} : blur c τ = Aᵀ * A → ‖y‖ ≤ L →
      Enters B L τ (vec (toEuclideanLin Aᵀ y) 0)

theorem Stencil.exists_mass_diff_le_exp_pow_mul_mass (n : ℕ) {L : ℝ} (hL : 0 < L) : ∃ C > 0, ∀ {c : Chain n} (B : Blurred c) {τ r u}
    {φ : Test (Fin n) ℝ}, Enters B L τ u → τ ≤ r → (∀ x, 0 ≤ φ x) →
    c.mass 1 r (S.diff u φ) ≤ C * exp ((τ - r) / c.z) ^ k * c.mass 1 (r + c.z * log 2) φ := by
  obtain ⟨C, pC, H⟩ := ((eventually_gt_atTop 0).and
    ((Finset.Iic n).eventually_all.2 fun j _ => S.kernel_le j L)).exists
  refine ⟨C * L ^ k * 2 ^ n, by positivity, fun {c} B τ r u φ en l pos => ?_⟩
  have o : exp ((τ - r) / c.z) ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) c.z_nonneg)
  have key {j} (hj : j ≤ n) {y : Euc (Fin j)} (h : ‖y‖ ≤ exp ((τ - r) / c.z) * L) (x) :
      S.kernel y x ≤ C * (exp ((τ - r) / c.z) * L) ^ k * bell ((2⁻¹ : ℝ) • x) := by
    have := bell_pos ((2⁻¹ : ℝ) • x)
    grw [H j (by simpa) y x (by nlinarith), h]
  rw [show C * L ^ k * 2 ^ n * exp ((τ - r) / c.z) ^ k = C * (exp ((τ - r) / c.z) * L) ^ k * 2 ^ n by ring]
  obtain @⟨t, h⟩ | @⟨A, y, e, h⟩ := en
  · refine S.mass_diff_atom B pos (by positivity) t (key B.le ?_)
    grw [← h, ← B.size_eq]; simp [Blurred.size, norm_smul]
  · have := S.mass_diff_axis B pos (r := r) (A := exp ((r - τ) / c.z) • A) (by positivity)
      (by rw [blur_eq_sq c r τ, e]; simp [smul_smul, sq]) (exp ((τ - r) / c.z) • y)
      (key le_rfl (by simpa [norm_smul, exp_pos] using h))
    have one : exp ((τ - r) / c.z) * exp ((r - τ) / c.z) = 1 := by rw [← exp_add, ← exp_zero]; ring_nf
    simpa [smul_smul, one] using this

end FormsAsCovers.Infinity.Patch

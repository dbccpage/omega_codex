import Gln.GaussianModel.AllRanks.EntryTimes.SmoothedBalls.ApproximateValues
import Gln.GaussianModel.AllRanks.EntryTimes.StoppingTime

noncomputable section

namespace Grand.Entry

open MeasureTheory 𝔸 Set Real
open BallForms (gauss)
open scoped RealInnerProductSpace Matrix

variable {n : ℕ} {c : Chain n} {ε s τ τ₀ k w : ℝ} {ξ u : Euc (Fin n)} {M : ℕ}

theorem shear_apply (a : ℝ) (ξ u : Euc (Fin n)) : shear a ξ u = u + (a ^ 2 * ⟪ξ, u⟫) • ξ := rfl

theorem slabSchwartzFunction_apply (hε : 0 < ε) (u) : slabSchwartzFunction ε ξ u = round _ 1 ((ε ^ 4)⁻¹ • u + (⟪ξ, u⟫ / ε ^ 8) • ξ) := by
  rw [slabSchwartzFunction, subst_apply, round_apply (by positivity), shear_apply]
  congr 1
  module

theorem isBump_pow_four_slab (hε : 0 < ε) (ξ : Euc (Fin n)) : IsBump (ε ^ 4) (slabSchwartzFunction ε ξ) := (isBump_round (by positivity)).subst _ fun u l => l.trans <| by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), shear_apply, norm_add_sq_real, inner_smul_right, real_inner_comm ξ u, mul_assoc, ← sq, add_assoc]
  exact le_add_of_nonneg_right (by positivity)

theorem slabConst_pos (hε : 0 < ε) (ξ : Euc (Fin n)) : 0 < slabConst ε ξ := by unfold slabConst; positivity

variable (c) in
def depth (ξ : Euc (Fin n)) (r : ℝ) : ℝ := √(ξ ⬝ᵥ blur c r *ᵥ ξ)

theorem depth_eq (r τ) : depth c ξ r = exp ((r - τ) / c.z) * depth c ξ τ := by
  rw [depth, blur_eq_sq c r τ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sqrt_mul (sq_nonneg _), sqrt_sq (exp_nonneg _), depth]

theorem exp_shift (p : 0 < c.z) (hw : 0 < w) (τ) : exp ((τ + c.z * log w - τ) / c.z) = w := by
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ p.ne', exp_log hw]

theorem depth_le (hξ : ‖ξ‖ = 1) (r) : depth c ξ r ≤ spread c r := by
  obtain ⟨B, e⟩ := Tube.exists_gram (blur_nonneg c r)
  refine sqrt_le_sqrt ?_
  rw [e, Matrix.trace_mul_comm]
  refine (Tube.quad_gram B ξ).trans_le (Finset.sum_le_sum fun i _ => ?_)
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, ← sq, ← EuclideanSpace.real_norm_sq_eq, hξ] using Finset.sum_mul_sq_le_sq_mul_sq .univ (B i) ξ.ofLp

def profile (ξ : Euc (Fin n)) (s : ℝ) : ℝ := ∫ x, round _ 1 ((s * x) • ξ) ∂normal

theorem mul_profile_le (hξ : ‖ξ‖ = 1) (hs : 0 ≤ s) : s * profile ξ s ≤ 2 :=
  have b := isBump_round (E := Euc (Fin n)) one_pos
  (normal_thin (f := fun x => round _ 1 (x • ξ)) hs zero_le_one (fun _ => b.nonneg _) (fun _ => b.le_one _)
    fun x l => b.support (by simpa [norm_smul, hξ])).trans_eq (mul_one 2)

variable (n) in
theorem exists_profile_sub_le : ∃ C ≥ 0, ∀ {ξ : Euc (Fin n)} {s}, ‖ξ‖ = 1 → 0 ≤ s → |profile ξ s - 1| ≤ C * s := by
  obtain ⟨L, hL, lip⟩ := exists_lipschitz (round (Euc (Fin n)) 1)
  have b := isBump_round (E := Euc (Fin n)) one_pos
  refine ⟨L * ∫ x, |x| ∂normal, by positivity, fun {ξ s} hξ hs => ?_⟩
  have := norm_integral_le_of_norm_le (μ := normal) (f := fun x => round _ 1 ((s * x) • ξ) - 1) (g := fun x => L * s * |x|)
    (ProbabilityTheory.IsGaussian.integrable_id.abs.const_mul _)
    (.of_forall fun x => by simpa [b.zero, norm_smul, hξ, abs_of_nonneg hs, mul_assoc] using lip ((s * x) • ξ) 0)
  rwa [integral_sub (integrable_of_abs_le (by fun_prop) fun _ => b.abs_le _) (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_const_mul, mul_right_comm] at this

theorem exists_hasTotal_profile (hξ : ‖ξ‖ = 1) : ∃ T ≤ 4, HasTotal (fun s => profile ξ (exp s)) 1 T ∧ ∀ ε, slabConst ε ξ = (ε ^ 8 * exp T) ^ 2 := by
  obtain ⟨C, -, H⟩ := exists_profile_sub_le n
  have b := isBump_round (E := Euc (Fin n)) one_pos
  have le (s) : profile ξ (exp s) ≤ 2 * exp (-s) := by rw [exp_neg, le_mul_inv_iff₀' (exp_pos s)]; exact mul_profile_le hξ (exp_nonneg s)
  obtain ⟨T, h⟩ := exists_hasTotal (g := fun s => profile ξ (exp s))
    (continuous_of_dominated (fun _ => Continuous.aestronglyMeasurable (by fun_prop)) (fun _ => .of_forall fun _ => b.abs_le _) (integrable_const 1)
      (.of_forall fun _ => by fun_prop)) (fun s _ => H hξ (exp_nonneg s))
    fun s _ => (abs_of_nonneg (integral_nonneg fun _ => b.nonneg _)).trans_le (le s)
  refine ⟨T, (h.le (τ := 0) (K := 2) (hasTotal_step 0) one_pos (fun s l => ?_) fun s l => by simpa [l] using le s).trans (by norm_num), h,
    fun ε => by simp only [← h.2, one_mul]; rfl⟩
  exact (integral_mono_of_nonneg (.of_forall fun _ => b.nonneg _) (integrable_const 1) (.of_forall fun _ => b.le_one _)).trans (by simp [l, exp_nonneg])

variable (n) in
theorem exists_integral_slab_sub_profile_le : ∃ C > 0, ∀ (c : Chain n) {ε} (ξ r), 0 < ε →
    |∫ v, slabSchwartzFunction ε ξ v ∂gauss (blur c r) - profile ξ (depth c ξ r / ε ^ 8)| ≤ C * (spread c r / ε ^ 4) := by
  obtain ⟨L, hL, lip⟩ := exists_lipschitz (round (Euc (Fin n)) 1)
  obtain ⟨C, hC, H⟩ := exists_abs_integral_le n 1
  refine ⟨L * C, by positivity, fun c ε ξ r hε => ?_⟩
  have := H (f := fun v => slabSchwartzFunction ε ξ v - round _ 1 ((⟪ξ, v⟫ / ε ^ 8) • ξ)) (K := L * (ε ^ 4)⁻¹) (blur_nonneg c r) (by positivity) fun v => by
    grw [slabSchwartzFunction_apply hε, lip, add_sub_cancel_right, norm_smul, norm_of_nonneg (by positivity), mul_assoc, pow_one]
  rw [integral_sub (integrable_gauss _ continuous_id' _) (integrable_gauss _ (by fun_prop) _),
    integral_inner_gauss (blur_nonneg c r) ξ (f := fun x => round _ 1 ((x / ε ^ 8) • ξ)) (by fun_prop)] at this
  simp only [profile, div_mul_eq_mul_div, spread]
  exact this.trans_eq (by ring)

theorem depth_mul_integral_slab_le_two (hξ : ‖ξ‖ = 1) (hε : 0 < ε) (r) : depth c ξ r / ε ^ 8 * ∫ v, slabSchwartzFunction ε ξ v ∂gauss (blur c r) ≤ 2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine gauss_thin (blur_nonneg c r) ξ (by positivity) (isBump_pow_four_slab hε ξ).nonneg (isBump_pow_four_slab hε ξ).le_one fun v l =>
    (slabSchwartzFunction_apply hε v).trans ((isBump_round one_pos).support ?_)
  have le (x) : |⟪ξ, x⟫| ≤ ‖x‖ := by simpa [hξ] using abs_real_inner_le_norm ξ x
  refine le_trans ?_ (le _)
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hξ,
    show (ε ^ 4)⁻¹ * ⟪ξ, v⟫ + ⟪ξ, v⟫ / ε ^ 8 * 1 ^ 2 = ((ε ^ 4)⁻¹ + (ε ^ 8)⁻¹) * ⟪ξ, v⟫ by ring, abs_mul, abs_of_pos (by positivity)]
  grw [← l, add_mul, inv_mul_cancel₀ (by positivity)]
  exact le_add_of_nonneg_left (by positivity)

theorem Blurred.Apart.far {B : Blurred c} (ap : B.Apart τ₀ M 1 1) (hk : k ≤ exp ((τ₀ - τ) / c.z)) (kw : k * (2 * w) ≤ 1) (hu : ‖u‖ ≤ 1) (t)
    (h : t = 0 → ‖u‖ = 1) : B.Far τ M w k (vec u 0) t := by
  obtain rfl | ne := eq_or_ne t 0
  · exact fun _ => .inr (by simpa [h rfl])
  refine fun m => (ap t ne m).imp (fun l => by grw [B.size_eq τ τ₀, ← l, mul_one, hk]) fun l => ?_
  rw [map_zero, sub_zero] at l
  rw [real_vec]
  linarith [norm_le_insert' (real (B.atom t)) u]

variable (n) in
theorem exists_lowerBound_G_gap_slab : ∃ C > 0, ∀ {c : Chain n} {N : Window} (A : Atoms c N) {ε τ : ℝ} {ξ}, ‖ξ‖ = 1 → 0 < ε → ε ≤ 2⁻¹ → Iio τ ⊆ c.times N.mod →
    spread c τ ≤ ε ^ 4 → depth c ξ τ ≤ ε ^ 8 → A.Misses τ 2 0 →
    τ - C * c.z ∈ lowerBounds ((fun u => c.G (gap (slabSchwartzFunction ε ξ) N.mod (vec u 0))) '' Metric.sphere 0 1) := by
  obtain ⟨C, hC, H⟩ := exists_le_G_gap n
  obtain ⟨C₁, h₁, H₁⟩ := exists_integral_slab_sub_profile_le n
  obtain ⟨C₂, h₂, H₂⟩ := exists_profile_sub_le n
  refine ⟨(C₁ + C₂ + C) * 2, by positivity, fun {c N} A ε τ ξ hξ hε ε1 sub sp dp m => forall_mem_image.2 fun u hu => ?_⟩
  rw [mem_sphere_zero_iff_norm] at hu
  have β := isBump_pow_four_slab hε ξ
  have small : ε ^ 4 ≤ 2⁻¹ := by grw [ε1]; norm_num
  obtain s | p := z_cases c
  · refine le_trans (by simp [s]) (le_G_gap_of_sharp (τ := τ) s β fun t l => ⟨sub l, fun x g => by_contra fun z => ?_⟩)
    have near := abs_le.1 ((abs_norm_sub_norm_le _ _).trans (((β.lives ..).near z).trans small))
    rw [real_vec, hu] at near
    obtain ⟨a, e, h⟩ := (A.sharp s t (sub l) (real x, 0)).1 ⟨finite x, N.inCell_zero.2 (by simpa using (β.lives ..).mem z), g⟩
    have ne : a ≠ 0 := by rintro rfl; norm_num [show real x = 0 by simpa using (congrArg Prod.fst e).symm] at near
    linarith [h ne, m a ne ⟨by simp [e], by simp [e]; linarith [near.2]⟩]
  obtain ⟨L⟩ := A.nonempty_lift p
  have ap : L.Apart τ N.mod 1 1 := by simpa using L.apart (w := 1) (τ := τ) (by simpa) one_ne_zero
  have := H L.toBlurred (C₁ + C₂) β sp (fun t ne => ap.far (u := 0) (by simp) (by linarith) (by simp) t fun h => (ne h).elim) le_rfl
    (fun t => ap.far (by simp) (by linarith) hu.le t fun _ => hu) (hasTotal_step τ) (fun r l => ?_)
    fun r l => by rw [indicator_of_notMem (by simpa)]; positivity
  · linarith
  have e₁ := H₁ c ξ r hε
  have e₂ := H₂ (s := depth c ξ r / ε ^ 8) hξ (by unfold depth; positivity)
  grw [spread_eq c r τ, sp, mul_div_cancel_right₀ _ (by positivity)] at e₁
  replace e₂ := e₂.trans (c := C₂ * exp ((r - τ) / c.z)) (by grw [depth_eq r τ, dp, mul_div_cancel_right₀ _ (by positivity)])
  rw [indicator_of_mem (mem_Iic.2 l), Pi.one_apply]
  linarith [neg_le_of_abs_le e₁, neg_le_of_abs_le e₂]

theorem nonempty_sphere (c : Chain n) : (Metric.sphere (0 : Euc (Fin n)) 1).Nonempty := (exists_norm c zero_le_one).imp (by simp)

variable (n) in
theorem exists_across_sub_le : ∃ C > 0, ∀ {c : Chain n} {N : Window} (B : Blurred c) {ε τ T : ℝ} {ξ}, ‖ξ‖ = 1 → 0 < ε → ε ≤ 2⁻¹ → Sparse c (ε⁻¹ ^ 2) →
    spread c τ ≤ ε⁻¹ → ε ≤ depth c ξ τ → B.Apart τ N.mod 1 1 → HasTotal (fun r => profile ξ (depth c ξ r / ε ^ 8)) 1 T →
    |across c N ε ξ - T| ≤ C * ε * c.z := by
  obtain ⟨C₁, h₁, H₁⟩ := exists_integral_slab_sub_profile_le n
  obtain ⟨C₂, h₂, H₂⟩ := exists_le_G_gap n
  obtain ⟨C₃, h₃, H₃⟩ := exists_G_gap_le n
  refine ⟨max ((max C₁ 2 + C₂) * 2) ((max C₁ (π * n * 2) + C₃) * 2 + π * n * 9), by positivity, fun {c N} B ε τ T ξ hξ hε ε1 S sp dp ap hT => ?_⟩
  have p := B.z_pos
  have β := isBump_pow_four_slab hε ξ
  have pow {a b : ℕ} (l : a ≤ b) : ε ^ b ≤ ε ^ a := pow_le_pow_of_le_one hε.le (by linarith) l
  have k1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 (by linarith)
  have e₁ := exp_shift p (pow_pos hε 6) τ
  set τ₁ := τ + c.z * log (ε ^ 6) with hτ
  have sp₁ : spread c τ₁ ≤ ε ^ 5 := by grw [spread_eq c τ₁ τ, e₁, sp]; exact le_of_eq (by field_simp)
  have far {u} := ap.far (u := u) (k := ε⁻¹) (τ := τ₁) (w := ε ^ 4)
    (by grw [← neg_sub, neg_div, exp_neg, e₁, pow (by decide : 1 ≤ 6), pow_one]) (by field_simp; grw [ε1]; norm_num)
  have early (r) : |∫ v, slabSchwartzFunction ε ξ v ∂gauss (blur c r) - profile ξ (depth c ξ r / ε ^ 8)| ≤ C₁ * ε * exp ((r - τ₁) / c.z) := by
    grw [H₁ c ξ r hε, spread_eq c r τ₁, sp₁]
    exact le_of_eq (by field_simp)
  have late {x r} (h : depth c ξ r / ε ^ 8 * x ≤ 2) : x ≤ 2 * ε * exp ((τ₁ - r) / c.z) := by
    have := hε.trans_le dp
    rw [depth_eq r τ₁, depth_eq τ₁ τ, e₁, ← le_div_iff₀' (by positivity)] at h
    grw [h, ← dp, ← neg_sub r, neg_div, exp_neg]
    exact le_of_eq (by field_simp)
  have low : T - (max C₁ 2 + C₂) * 2 * ε * c.z ∈ lowerBounds ((fun u => c.G (gap (slabSchwartzFunction ε ξ) N.mod (vec u 0))) '' Metric.sphere 0 1) := by
    refine forall_mem_image.2 fun u hu => ?_
    rw [mem_sphere_zero_iff_norm] at hu
    have := H₂ B (max C₁ 2 * ε) β (sp₁.trans (pow (by decide))) (Blurred.Apart.one (fun t ne => far (u := 0) (by simp) t fun h => (ne h).elim) β.pos k1) k1
      (fun t => far hu.le t fun _ => hu) hT (fun r _ => by grw [← le_max_left]; linarith [neg_le_of_abs_le (early r)])
      fun r _ => by grw [← le_max_right]; exact late (mul_profile_le hξ (by unfold depth; positivity))
    rw [div_inv_eq_mul] at this
    linarith
  refine abs_le.2 ⟨?_, ?_⟩
  · grw [← le_max_left, across, ← le_csInf ((nonempty_sphere c).image _) low]
    linarith
  obtain ⟨v, l, e⟩ := exists_axis (c := c) (τ := τ + c.z * log ε⁻¹) one_pos (by grw [spread_add p (by positivity), ← depth_le hξ, ← dp, inv_mul_cancel₀ hε.ne'])
  have len : τ + c.z * log ε⁻¹ - τ₁ = 7 * c.z * log ε⁻¹ := by simp [hτ]; ring
  have := H₃ B (max C₁ (π * n * 2) * ε) S β ((pow (Nat.zero_le 4)).trans (by simp [NeZero.one_le])) (sp₁.trans (pow (by decide)))
    (fun t ne => far (u := 0) (by simp) t fun h => (ne h).elim) k1 (sub_nonneg.1 (len ▸ mul_nonneg (by positivity) (log_nonneg k1))) (B.steady_axis l)
    ((bump_of_mem (by simp)).trans (β.support (by rw [map_zero, zero_sub, norm_neg, real_vec, e]; exact pow (Nat.zero_le 4)))) hT
    (fun r _ => by grw [← le_max_left]; linarith [le_of_abs_le (early r)]) fun r _ => ?_
  · have small : ε ^ 4 / N.mod * ε⁻¹ ^ 2 * (7 * c.z * log ε⁻¹ + 2 * c.z) ≤ 9 * ε * c.z := calc
      _ ≤ ε ^ 4 / 1 * ε⁻¹ ^ 2 * (7 * c.z * ε⁻¹ + 2 * (c.z * ε⁻¹)) := by
        have := log_nonneg k1
        gcongr
        exacts [mod_cast NeZero.one_le, log_le_self (by positivity), le_mul_of_one_le_right p.le k1]
      _ = _ := by field_simp; ring
    grw [len, div_inv_eq_mul, mul_assoc (π * n), small] at this
    grw [← le_max_right, across, csInf_le ⟨_, low⟩ (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 e))]
    linarith
  have : 0 ≤ ∫ v, slabSchwartzFunction ε ξ v ∂gauss (blur c r) := integral_nonneg β.nonneg
  grw [min_le_left, late (depth_mul_integral_slab_le_two hξ hε r), ← le_max_right]
  exact le_add_of_nonneg_of_le (integral_nonneg fun _ => (isBump_round one_pos).nonneg _) (le_of_eq (by ring))

variable (n) in
theorem exists_le_across : ∃ C > 0, ∀ {c : Chain n} {N : Window} (A : Atoms c N) {ε τ : ℝ} {ξ}, ‖ξ‖ = 1 → 0 < ε → ε ≤ 2⁻¹ → Iio τ ⊆ c.times N.mod →
    spread c τ ≤ ε⁻¹ → A.Misses τ 2 0 → τ - C * log ε⁻¹ * c.z ≤ across c N ε ξ := by
  obtain ⟨C, hC, H⟩ := exists_lowerBound_G_gap_slab n
  refine ⟨9 + 2 * C, by positivity, fun {c N} A ε τ ξ hξ hε ε1 sub sp m => ?_⟩
  have sp' := spread_cap_le (c := c) (pow_pos hε 8) τ
  have k1 : 2 ≤ ε⁻¹ := le_inv_of_le_inv₀ hε ε1
  grw [across, ← le_csInf ((nonempty_sphere c).image _) (H A hξ hε ε1 ((Iio_subset_Iio (cap_le ..)).trans sub)
    (sp'.trans (pow_le_pow_of_le_one hε.le (by linarith) (by decide))) ((depth_le hξ _).trans sp') (m.mono (cap_le ..) le_rfl)),
    ← sub_le_cap (pow_pos hε 8) ((pow_le_one₀ hε.le (by linarith)).trans (by linarith)) sp, show ε⁻¹ / ε ^ 8 = ε⁻¹ ^ 9 by ring, log_pow]
  push_cast
  nlinarith [log_le_log two_pos k1, log_two_gt_d9, mul_nonneg hC.le c.z_nonneg]

variable (n) in
theorem exists_blur_sub_le : ∃ C ≥ 2, ∀ {c : Chain n} {N : Window} (A : Atoms c N) {ε τ : ℝ} {ξ : Euc (Fin n)}, ‖ξ‖ = 1 → 0 < ε → C * ε ≤ 1 → 0 < c.z →
    Sparse c (ε⁻¹ ^ 2) → spread c τ ≤ ε⁻¹ → A.Misses τ 2 0 →
    |ξ ⬝ᵥ blur c τ *ᵥ ξ - slabConst ε ξ * exp (2 * max (τ - across c N ε ξ) 0 / c.z)| ≤ C * (1 + spread c τ ^ 2) * ε := by
  obtain ⟨C₁, h₁, H₁⟩ := exists_lowerBound_G_gap_slab n
  obtain ⟨C₂, h₂, H₂⟩ := exists_across_sub_le n
  obtain ⟨C, hC⟩ : ∃ C, max (max 2 (4 * C₂)) (max (exp 4 ^ 2) (exp 4 ^ 2 * exp (2 * C₁))) ≤ C := ⟨_, le_rfl⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨C2, l₂⟩, l₄, l₁⟩ := hC
  refine ⟨C, C2, fun {c N} A ε τ ξ hξ hε Cε p S sp m => ?_⟩
  have ε1 : ε ≤ 2⁻¹ := by nlinarith only [C2, Cε, hε]
  have pow {a b : ℕ} (l : a ≤ b) : ε ^ b ≤ ε ^ a := pow_le_pow_of_le_one hε.le (by linarith) l
  obtain ⟨T, T4, hT, e⟩ := exists_hasTotal_profile hξ
  have κ0 := slabConst_pos hε ξ
  have κ : slabConst ε ξ ≤ C * ε := by grw [e, T4, mul_pow, l₄, ← pow_mul, pow (by decide : 1 ≤ 8 * 2), pow_one, mul_comm]
  have d0 : 0 ≤ depth c ξ τ := sqrt_nonneg _
  have mono : Monotone fun x => slabConst ε ξ * exp (2 * x / c.z) := fun _ _ _ => by dsimp only; gcongr
  have pos : 0 ≤ C * spread c τ ^ 2 * ε := by positivity
  have pos' : 0 ≤ slabConst ε ξ * exp (2 * (τ - across c N ε ξ) / c.z) := by positivity
  rw [mono.map_max, show ξ ⬝ᵥ blur c τ *ᵥ ξ = depth c ξ τ ^ 2 from (sq_sqrt (Tube.quad_nonneg (blur_nonneg c τ) ξ)).symm]
  simp only [mul_zero, zero_div, exp_zero, mul_one]
  obtain dp | dp := le_total (depth c ξ τ) ε
  · refine (abs_sub_le_of_nonneg_of_le (n := C * ε) (sq_nonneg _) (by nlinarith only [d0, dp, C2, ε1]) (by positivity) (max_le ?_ κ)).trans (by linarith)
    have := H₁ A (τ := τ + c.z * log (ε ^ 7)) hξ hε ε1 (by simp [c.times_of_z_pos _ p])
      (by grw [spread_add p (by positivity), sp, ← pow (by decide : 4 ≤ 6)]; exact le_of_eq (by field_simp))
      (by grw [depth_eq _ τ, exp_shift p (by positivity), dp, ← pow_succ])
      (m.mono (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos p.le (log_nonpos (by positivity) (by simpa using pow (Nat.zero_le 7))))) le_rfl)
    grw [across, ← le_csInf ((nonempty_sphere c).image _) this, e, T4, ← l₁,
      show 2 * (τ - (τ + c.z * log (ε ^ 7) - C₁ * c.z)) / c.z = 2 * C₁ - log (ε ^ 7) - log (ε ^ 7) by field_simp; ring, exp_sub, exp_sub, exp_log (by positivity)]
    field_simp
    linarith
  have dpos := hε.trans_le dp
  obtain ⟨L⟩ := A.nonempty_lift p
  have h := H₂ (N := N) L.toBlurred hξ hε ε1 S sp dp (by simpa using L.apart (w := 1) (τ := τ) (by simpa) one_ne_zero)
    ((hT.comp p (τ - c.z * log (depth c ξ τ / ε ^ 8))).congr (fun r => by
      rw [← sub_add, add_div, mul_div_cancel_left₀ _ p.ne', exp_add, exp_log (by positivity), depth_eq r τ, mul_div_assoc]) rfl rfl)
  obtain ⟨x, hx⟩ : ∃ x, (τ - across c N ε ξ) / c.z = x + log (depth c ξ τ / ε ^ 8) - T :=
    ⟨(τ - across c N ε ξ) / c.z + T - log (depth c ξ τ / ε ^ 8), by ring⟩
  have small : |2 * x| ≤ 2 * (C₂ * ε) := by
    rw [div_eq_iff p.ne'] at hx
    obtain ⟨a, b⟩ := abs_le.1 h
    exact abs_le.2 ⟨le_of_mul_le_mul_right (by linarith) p, le_of_mul_le_mul_right (by linarith) p⟩
  have eq : slabConst ε ξ * exp (2 * (τ - across c N ε ξ) / c.z) = depth c ξ τ ^ 2 * exp (2 * x) := by
    simp only [e, mul_div_assoc, hx]
    simp only [two_mul, exp_add, exp_sub, exp_log (div_pos dpos (pow_pos hε 8))]
    field_simp
  have : |depth c ξ τ ^ 2 * exp (2 * x) - depth c ξ τ ^ 2| ≤ C * spread c τ ^ 2 * ε := by
    grw [← mul_sub_one, abs_mul, abs_sq, abs_exp_sub_one_le (small.trans (by nlinarith only [l₂, Cε, hε])), small, depth_le hξ, ← l₂]
    linarith
  rw [← eq] at this
  grind

end Grand.Entry

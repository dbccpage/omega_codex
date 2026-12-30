import Gln.GaussianModel.FiniteCovers.Diffusion.MainTermCancellation
import Gln.GaussianModel.FiniteCovers.Cells.BallVolumes

noncomputable section
namespace FiniteCoverTheory.Diffusion
open GaussianFoundations GaussianFoundations.Rules Filter Topology MeasureTheory Set Metric

variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} (F : Factor C) {h r u : ℝ} {n : ℕ} {θ ϑ : Z}

def wall (h r : ℝ) : ℝ → Z → ℝ := cutoffProfile (h • plateau r) (excess F)

section
variable (p : 0 < h) (q : 0 < r)
include p q

theorem isOpen_thin : IsOpenProfile (h • plateau (Z := Z) r) := (isBump_plateau q).isOpen.smul p.le

theorem isOpen_wall (u) : IsOpenProfile (wall F h r u) := isOpenProfile_cutoffProfile (isOpen_thin p q) (continuous_excess F) u

theorem le_sum_wall {u : Fin n → ℝ} (mem : ∀ j : Fin n, u j ∈ Ioo (j * h) (j * h + h)) (near : dist θ 1 ≤ r) (long : excess F ϑ 0 ≤ n * h) :
    h * (excess F ϑ 0 - excess F θ 0 - (speed F + 2) * h) ≤ ∑ j, (wall F h r (u j) ϑ - wall F h r (u j) θ) ^ 2 := by
  have o := isOpen_thin (Z := Z) p q
  let φ (j : ℕ) := max (excess F θ h + h) (min (excess F ϑ 0 - h) (j * h))
  calc _ ≤ h * (φ n - φ 0) := by
        refine mul_le_mul_of_nonneg_left ?_ p.le
        have : 0 ≤ excess F θ h := exc_nonneg ..
        have := excess_le_add F (θ := θ) p.le
        simp only [φ]; grind
    _ ≤ _ := by
        rw [← Finset.sum_range_sub, Finset.sum_range, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        obtain ⟨a, b⟩ := mem j
        by_cases k : excess F θ h < u j ∧ u j ≤ excess F ϑ 0
        · have x : h ≤ wall F h r (u j) θ := le_trans (by simp [cut, plateau_eq q near]) (cut_le_cutoffProfile o p.le k.1)
          have y : wall F h r (u j) ϑ ≤ 0 := (cutoffProfile_le_iff o).2 ⟨le_rfl, fun t z l => (l.not_ge <| k.2.trans <| excess_mono₃
            (F.K_anti ((isBump_cone _).profile.shift _) ((isBump_cone _).profile.shift _) fun _ => cone_anti z _) le_rfl).elim⟩
          have : φ (j + 1) - φ j ≤ h := by simp only [φ]; grind
          nlinarith
        · rw [show φ (j + 1) = φ j by simp only [φ]; grind]; simp [sq_nonneg]

end

variable [Linear Z]

theorem exists_steep (w : 2 * mass (cone (Z := Z) 0) ≤ F.width) : ∃ A > (0 : ℝ), ∃ ρ ∈ Ioc (0 : ℝ) 2⁻¹, ∀ h > (0 : ℝ), ∀ r ∈ Ioc (0 : ℝ) 2⁻¹,
    ∀ (n) (u : Fin n → ℝ), (∀ j : Fin n, u j ∈ Ioo (j * h) (j * h + h)) → speed F * r ≤ n * h → ∀ x : Z, A * h / 4 ≤ dist x 1 → dist x 1 ≤ r / 2 →
      volume.real (ball (1 : Z) (ρ * r)) * h ^ 2 ≤ ∑ j, ∫ z, (wall F h r (u j) (z * x) - wall F h r (u j) z) ^ 2 := by
  obtain ⟨c, c0, low⟩ := le_excess F w
  have s := speed_pos F
  obtain ⟨ρ, ⟨ρ0, ρ1⟩, ρc⟩ : ∃ ρ ∈ Ioc (0 : ℝ) 2⁻¹, (c + speed F) * ρ = c / 16 :=
    ⟨c / 16 / (c + speed F), ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith⟩, by field_simp⟩
  refine ⟨64 * (speed F + 3) / c, by positivity, ρ, ⟨ρ0, ρ1⟩, fun h p r ⟨q, r1⟩ n u mem long x far near => ?_⟩
  obtain ⟨k, a, b⟩ := exists_pow (dist_pos.1 (lt_of_lt_of_le (by positivity) far)) near (by linarith)
  have k0 : (0 : ℝ) < k := pos_of_mul_pos_left (b := dist x 1) (by linarith [Cells.dist_pow_le x k]) dist_nonneg
  let g (z) := ∑ j, (wall F h r (u j) (z * x) - wall F h r (u j) z) ^ 2
  have int j : Integrable fun z => (wall F h r (u j) (z * x) - wall F h r (u j) z) ^ 2 := by
    have o := isOpen_wall F p q (u j)
    have b := Zeros.IsOpenProfile.isBdd ⟨o.1, o.2, o.3, o.4⟩
    have d := (b.comp_homeomorph (.mulRight x)).sub b
    simp only [sq]; exact (d.mul d).integrable
  have int' i : Integrable fun z => g (z * x ^ (i : ℕ)) := (integrable_finsetSum _ fun j _ => int j).comp_mul_right _
  have key : ∀ θ ∈ ball (1 : Z) (ρ * r), k * h ^ 2 ≤ ∑ i ∈ .range k, g (θ * x ^ i) := fun θ (m : dist θ 1 < _) => by
    have d (i : ℕ) : dist (θ * x ^ i) (x ^ i) = dist θ 1 := by rw [← dist_mul_right θ 1 (x ^ i), one_mul]
    have le i (l : i ≤ k) : dist (θ * x ^ i) 1 ≤ r := by grw [dist_triangle _ (x ^ i), d, Cells.dist_pow_le, l, a, m, ρ1]; linarith
    refine le_trans ?_ (Finset.sum_le_sum fun i l => le_sum_wall F p q mem (le i (Finset.mem_range_le l)) (by
      grw [excess_le, mul_assoc, ← pow_succ, le _ (Finset.mem_range.1 l), long]))
    simp only [mul_assoc θ, ← pow_succ]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_range_sub fun i => excess F (θ * x ^ i) 0]
    simp only [pow_zero, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have t := dist_triangle_left (x ^ k) 1 (θ * x ^ k)
    rw [d] at t
    have far : 16 * (speed F + 3) * h ≤ c * dist x 1 := by grw [← far]; apply le_of_eq; field_simp; ring
    linear_combination h * (low _ ((le k le_rfl).trans r1) + excess_le F θ + c * t + c * b + (c + speed F) * m.le + r * ρc + c / 8 * a + k / 8 * far +
      (by positivity : 0 ≤ k * (speed F + 3) * h))
  have i := integrable_finsetSum (.range k) fun i _ => int' i
  have := (setIntegral_ge_of_const_le measurableSet_ball measure_ball_ne_top key i.integrableOn).trans
    (setIntegral_le_integral i (.of_forall fun _ => by dsimp only [Pi.zero_apply, g]; positivity))
  rw [integral_finsetSum _ fun i _ => int' i] at this
  simp only [integral_mul_right_eq_self g, Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul] at this
  rw [← integral_finsetSum _ fun j _ => int j]
  exact le_of_mul_le_mul_left ((mul_left_comm ..).trans_le this) k0

variable [C.Wide] [C.Flat] [C.OneWidth] [C.Subadditive] [C.Cancels] [C.Composes] {κ : Measure Z} {S : Zeros.Spectrum Z} (H : Cross.Solved C κ S)
include H

theorem eventually_marginal_inequality (w : mass (cone (Z := Z) 0) < F.width) {δ : ℝ} (d : 0 < δ) : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ h in 𝓝[>] 0, ∀ n : ℕ,
    n * h ≤ 1 - rk (base F 0) → ∃ u : Fin n → ℝ, (∀ j : Fin n, u j ∈ Ioo (j * h) (j * h + h) ∧ C.Fin (wall F h r (u j))) ∧
      ∑ j, C.E (wall F h r (u j)) ≤ 3 * δ * mass (plateau (Z := Z) r) := by
  have B := bdl_coneBase F H 0
  obtain ⟨b, b0, small⟩ := ((eventually_ge_atTop 0).and (((tendsto_h1 (isSubbundlePair_bot B)).add
    ((tendsto_h0 (isSubbundlePair_top B)).comp tendsto_neg_atTop_atBot)).eventually_lt_const (by simpa using d))).exists
  obtain ⟨c, c0, lip⟩ := exists_energy_le H
  set e := ht (base F 0) + δ
  have e0 : 0 ≤ e := add_nonneg (ht_nonneg B) d.le
  have near {f : ℝ → ℝ} {c} (k : Continuous f) (l : f 0 < c) : ∀ᶠ x in 𝓝[>] 0, f x < c := nhdsWithin_le_nhds (k.continuousAt.eventually_lt_const l)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2⁻¹), near (c := 2 * δ)
    (f := fun r => e * Real.exp (2 * r) - ht (base F 0) + 4 * b * speed F * r) (by fun_prop) (by simp [e, d])] with r ⟨q, r1⟩ hr
  have β := isBump_plateau (Z := Z) q
  have μ0 := mass_pos (z := 1) β.profile β.continuous (by simp [plateau])
  have ν0 : 0 < comass (plateau (Z := Z) r) := mass_pos (z := 1) (β.isOpen.mul Z.continuous_exp Z.exp_pos).profile
    (Z.continuous_exp.mul β.continuous) (by simp [plateau])
  have νμ : comass (plateau (Z := Z) r) ≤ Real.exp (2 * r) * mass (plateau (Z := Z) r) := by
    rw [mass, ← integral_const_mul]
    refine integral_mono (β.profile.integrable_mul Z.continuous_exp) (β.profile.integrable.const_mul _) fun σ => ?_
    obtain z | z := eq_or_ne (plateau r σ) 0
    · simp [z]
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ((le_abs_self _).trans ((abs_pos_le σ).trans (β.near z).le))) (β.nonneg σ)
  set μ := mass (plateau (Z := Z) r)
  set ν := comass (plateau (Z := Z) r)
  obtain ⟨t, t0, low⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (ht_base_le F H w d)
  filter_upwards [Ioo_mem_nhdsGT t0, near (c := 3 * δ * μ) (f := fun h => (e + speed F * h) * ν + (3 + 4 * e) * (h * (c * r⁻¹ ^ 2 + μ * ν)) +
    μ * (δ - ht (base F 0) + 2 * b * (speed F * (2 * r + h))) + b * h) (by fun_prop) (by linear_combination μ * hr + e * νμ)] with h ⟨p, ht⟩ hh n l
  have o := isOpen_thin (Z := Z) p q
  have fin : ∀ t ≥ 0, C.Fin (cut (h • plateau r) t) ∧ C.E (cut (h • plateau r) t) +
      mass (cut (h • plateau (Z := Z) r) t) * comass (cut (h • plateau (Z := Z) r) t) ≤ h ^ 2 * (c * r⁻¹ ^ 2 + μ * ν) := fun t z => by
    have a := (isOpen_cut o z).profile
    have k : IsBump (2 * r) (h * r⁻¹) (cut (h • plateau (Z := Z) r) t) := ⟨a.nonneg, fun n => β.near fun e => n (by simp [cut, e, z]), fun x y =>
      (abs_min_sub_le ..).trans (by simp only [Pi.smul_apply, smul_eq_mul]; grw [← mul_sub, abs_mul, abs_of_pos p, β.lipschitz, mul_assoc])⟩
    have := mul_le_mul (mass_mono a o.profile cut_le) (comass_mono a o.profile cut_le) (comass_nonneg a) (mass_nonneg o.profile)
    rw [mass_smul, comass_smul] at this
    exact ⟨k.fin H, by linear_combination this + lip k (by linarith)⟩
  refine (exists_family (a := 2 * comass (h • plateau (Z := Z) r)) (R := h * (3 * δ * μ)) o (continuous_excess F) ?_ ?_ p (by positivity) l).imp
    fun u k => ⟨k.1, le_of_mul_le_mul_left k.2 p⟩
  · rw [comass_smul]; exact lt_two_mul_self (mul_pos p ν0)
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * mass (h • plateau (Z := Z) r)),
    ((tendsto_h1 (isSubbundlePair_bot B)).comp (tendsto_atTop_add_const_right _ (-(h * μ)) tendsto_natCast_atTop_atTop)).eventually_le_const (mul_pos p p)]
    with n pos m tail
  refine (integral_gap_le F H (r := speed F * (2 * r + h)) (e := e) o p.le (funext fun σ => min_eq_right (mul_le_of_le_one_right p.le plateau_le))
    pos m fin (fun s k => low ⟨k.1, k.2.trans_lt ht⟩) b0 (by have := speed_pos F; positivity) fun θ z => ?_).trans ?_
  · have := speed_pos F
    grw [excess_le_add F p.le, excess_le, β.near (right_ne_zero_of_mul z), mul_add]
  · simp only [Function.comp_apply, ← sub_eq_add_neg] at tail small
    rw [mass_smul, comass_smul]
    linear_combination h * hh.le + h * μ * small.le + b * tail

theorem steep : Steep C.energy := fun ε e => by
  have ψ := isBump_cone (Z := Z) 0
  have m := mass_pos (z := 1) ψ.profile ψ.continuous (by simp [cone])
  obtain ⟨F, w⟩ := C.exists_wide (2 * mass (cone (Z := Z) 0))
  have M : 0 < 1 - rk (base F 0) := pos_of_mul_pos_right (by
    rw [mul_sub, base, F.rk_K ψ.profile, max_eq_left (by linarith)]; linarith) F.width_pos.le
  have s := speed_pos F
  obtain ⟨A, A0, ρ, ⟨ρ0, ρ1⟩, st⟩ := exists_steep F w
  obtain ⟨k, double⟩ := Linear.doubling Z
  let δ := ε / (4 * (2 / ρ) ^ k * A ^ 2)
  have d : 0 < δ := by positivity
  have near {c : ℝ} (p : 0 < c) : ∀ᶠ x in 𝓝[>] 0, x ≤ c := nhdsWithin_le_nhds (eventually_le_nhds p)
  obtain ⟨r, cheap, q : 0 < r, r1, r2⟩ := ((eventually_marginal_inequality F H (by linarith) d).and <| eventually_mem_nhdsWithin.and <|
    (near (c := 2⁻¹) (by positivity)).and (near (c := (1 - rk (base F 0)) / 2 / speed F) (by positivity))).exists
  obtain ⟨h, cheap, p : 0 < h, h1, h2, h3⟩ := (cheap.and <| eventually_mem_nhdsWithin.and <| (near d).and <|
    (near (c := r / 2 / A) (by positivity)).and (near (half_pos M))).exists
  rw [le_div_iff₀' (by positivity)] at r2 h2
  obtain ⟨n, short, long⟩ : ∃ n : ℕ, n * h ≤ 1 - rk (base F 0) ∧ 1 - rk (base F 0) < (n + 1) * h :=
    ⟨_, (le_div_iff₀ p).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ p).1 (Nat.lt_floor_add_one _)⟩
  obtain ⟨u, mem, sum⟩ := cheap n short
  have o := isOpen_thin (Z := Z) p q
  have β := isBump_plateau (Z := Z) q
  have v : 0 < volume.real (ball (1 : Z) (ρ * r)) := ENNReal.toReal_pos (measure_ball_pos _ _ (by positivity)).ne' measure_ball_ne_top
  refine ⟨A * h, ⟨by positivity, by linarith⟩, volume.real (ball (1 : Z) (ρ * r)) / A ^ 2, by positivity, n, fun j => wall F h r (u j),
    fun j => ⟨(mem j).2, fun z ne => ?_⟩, ?_, fun x a b => le_trans (le_of_eq (by field_simp))
      (st h p r ⟨q, r1⟩ n u (fun j => (mem j).1) (by linarith) x a (b.trans h2))⟩
  · linarith [abs_pos_le z, β.near (right_ne_zero_of_mul (((cutoffProfile_nonneg o).lt_of_ne' ne).trans_le (cutoffProfile_le o z)).ne')]
  have sq j : ∫ z, wall F h r (u j) z ^ 2 ≤ h * (h * mass (plateau (Z := Z) r)) := by
    rw [mass, ← integral_const_mul, ← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((β.profile.integrable.const_mul _).const_mul _) (.of_forall fun z =>
      (sq _).trans_le (mul_le_mul ((cutoffProfile_le o z).trans (mul_le_of_le_one_right p.le plateau_le)) (cutoffProfile_le o z) (cutoffProfile_nonneg o) p.le))
  have μ : mass (plateau (Z := Z) r) ≤ (2 / ρ) ^ k * volume.real (ball (1 : Z) (ρ * r)) := by
    refine le_trans ?_ (double 1 1 _ _ (by positivity) (by rw [le_div_iff₀ ρ0]; linarith))
    rw [show 2 / ρ * (ρ * r) = 2 * r by field_simp, ← integral_indicator_one measurableSet_ball]
    exact integral_mono β.profile.integrable ((integrableOn_const measure_ball_ne_top).integrable_indicator measurableSet_ball)
      (le_indicator (fun _ _ => plateau_le) fun z n => (not_not.1 (mt β.near n)).le)
  have μ0 := mass_nonneg β.profile
  have tail := Finset.sum_le_card_nsmul .univ _ _ fun j _ => sq j
  rw [Finset.card_fin, nsmul_eq_mul, ← mul_assoc] at tail
  grw [short, sub_le_self 1 (rk_nonneg (base F 0)), one_mul, mul_le_mul_of_nonneg_right h1 μ0] at tail
  rw [Finset.sum_add_distrib]
  calc _ ≤ 4 * δ * mass (plateau (Z := Z) r) := (add_le_add sum tail).trans_eq (by ring)
    _ ≤ _ := by grw [μ]; apply le_of_eq; simp only [δ]; field_simp

end FiniteCoverTheory.Diffusion

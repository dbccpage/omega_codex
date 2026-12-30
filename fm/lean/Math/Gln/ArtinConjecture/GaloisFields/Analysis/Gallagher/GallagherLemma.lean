import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Set
noncomputable section
namespace ArtinGaloisProofs.GallagherWindowSum

def ind (l δ : ℝ) : ℝ → ℝ := (Ico (l - δ) l).indicator fun _ => 1

theorem ind_nn (l δ y : ℝ) : 0 ≤ ind l δ y := indicator_nonneg (fun _ _ => zero_le_one) y

theorem ind_le (l δ y : ℝ) : ind l δ y ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) y

theorem ind_int (l δ : ℝ) : Integrable (ind l δ) := by
  refine (integrable_indicator_iff measurableSet_Ico).2 ?_
  exact integrableOn_const (by simp)

theorem ind_eq (l δ y : ℝ) : ind l δ y = if y < l ∧ l ≤ y + δ then 1 else 0 := by
  unfold ind
  simp only [indicator_apply, mem_Ico]
  split_ifs <;> first | rfl | (exfalso; grind)

theorem ind_mul_int (l l' δ δ' : ℝ) : Integrable fun y => ind l δ y * ind l' δ' y := by
  refine (ind_int l δ).mono' ((ind_int l δ).aestronglyMeasurable.mul (ind_int l' δ').aestronglyMeasurable) ?_
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ind_nn _ _ _) (ind_nn _ _ _))]
  exact mul_le_of_le_one_right (ind_nn _ _ _) (ind_le _ _ _)

theorem sub_abs_le_integral_ind_mul_ind {l l' δ : ℝ} (_hδ : 0 ≤ δ) : δ - |l - l'| ≤ ∫ y, ind l δ y * ind l' δ y := by
  have e : (fun y => ind l δ y * ind l' δ y) =
      (Ico (max (l - δ) (l' - δ)) (min l l')).indicator fun _ => (1 : ℝ) := by
    funext y
    rw [← Ico_inter_Ico]
    simp only [ind, indicator_apply, mem_inter_iff]
    split_ifs <;> simp_all
  rw [e, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Real.volume_Ico, ENNReal.toReal_ofReal']
  refine le_trans ?_ (le_max_left _ _)
  rcases le_total l l' with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right h, max_eq_left (by linarith), abs_of_nonneg (by linarith)]; linarith

theorem sum_exp_int : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
  refine Summable.of_nat_of_neg ?_ ?_ <;>
  · simpa using Real.summable_exp_neg_nat

theorem gauss_tri {u : ℝ} (ks : Finset ℤ) (h1 : ⌊u⌋ ∈ ks) (h2 : ⌊u⌋ + 1 ∈ ks) :
    Real.exp (-u ^ 2 / 4) ≤ Real.exp 2 * ∑ k ∈ ks, Real.exp (-|(k : ℝ)|) * max 0 (1 - |u - k|) := by
  set k : ℤ := ⌊u⌋ with hk
  have hl : (k : ℝ) ≤ u := Int.floor_le u
  have hr : u < k + 1 := Int.lt_floor_add_one u
  have hs : ∑ j ∈ ({k, k + 1} : Finset ℤ), Real.exp (-|(j : ℝ)|) * max 0 (1 - |u - j|) ≤
      ∑ j ∈ ks, Real.exp (-|(j : ℝ)|) * max 0 (1 - |u - j|) :=
    Finset.sum_le_sum_of_subset_of_nonneg (by simp [Finset.insert_subset_iff, h1, h2])
      fun j _ _ => mul_nonneg (Real.exp_pos _).le (le_max_left _ _)
  rw [Finset.sum_pair (by omega)] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)
  push_cast
  rw [abs_of_nonneg (show 0 ≤ u - k by linarith), abs_of_nonpos (show u - (k + 1 : ℝ) ≤ 0 by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith)]
  have hb : ∀ x : ℝ, |x| ≤ |u| + 1 → Real.exp (-u ^ 2 / 4) ≤ Real.exp 2 * Real.exp (-|x|) := by
    intro x hx
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [sq_nonneg (|u| - 2), sq_abs u]
  have b1 := hb k (by rcases abs_cases (k : ℝ) with h | h <;> rcases abs_cases u with h' | h' <;> linarith)
  have b2 := hb (k + 1) (by rcases abs_cases (k + 1 : ℝ) with h | h <;> rcases abs_cases u with h' | h' <;> linarith)
  nlinarith [mul_le_mul_of_nonneg_right b1 (show 0 ≤ 1 - (u - k) by linarith),
    mul_le_mul_of_nonneg_right b2 (show 0 ≤ 1 + (u - (k + 1 : ℝ)) by linarith)]

variable {ι : Type*}

def WindowedSum (s : Finset ι) (b l : ι → ℝ) (δ y : ℝ) : ℝ := ∑ m ∈ s, b m * ind (l m) δ y

theorem Fs_sq_int (s : Finset ι) (b l : ι → ℝ) (δ : ℝ) : Integrable fun y => WindowedSum s b l δ y ^ 2 := by
  have e : (fun y => WindowedSum s b l δ y ^ 2) =
      fun y => ∑ m ∈ s, ∑ n ∈ s, b m * b n * (ind (l m) δ y * ind (l n) δ y) := by
    funext y
    rw [sq, WindowedSum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => (ind_mul_int _ _ _ _).const_mul _

theorem sum_integral_ind_mul_ind_le_integral_sq (s : Finset ι) (b l : ι → ℝ) (δ c : ℝ) :
    ∑ m ∈ s, ∑ n ∈ s, b m * b n * ∫ y, ind (l m) δ y * ind (l n + c) δ y ≤ ∫ y, WindowedSum s b l δ y ^ 2 := by
  have hm : ∀ m n, Integrable fun y => b m * b n * (ind (l m) δ y * ind (l n + c) δ y) :=
    fun m n => (ind_mul_int _ _ _ _).const_mul _
  have e1 : ∑ m ∈ s, ∑ n ∈ s, b m * b n * ∫ y, ind (l m) δ y * ind (l n + c) δ y =
      ∫ y, WindowedSum s b l δ y * WindowedSum s b l δ (y - c) := by
    simp only [← integral_const_mul]
    simp only [← integral_finsetSum s fun n _ => hm _ n]
    rw [← integral_finsetSum s fun m _ => integrable_finsetSum _ fun n _ => hm m n]
    congr 1
    funext y
    rw [WindowedSum, WindowedSum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun n _ => ?_
    have : ind (l n + c) δ y = ind (l n) δ (y - c) := by
      simp only [ind_eq]; congr 1; apply propext; constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    rw [this]; ring
  rw [e1]
  have h2 : Integrable fun y => WindowedSum s b l δ (y - c) ^ 2 := (Fs_sq_int s b l δ).comp_sub_right c
  calc ∫ y, WindowedSum s b l δ y * WindowedSum s b l δ (y - c)
      ≤ ∫ y, (WindowedSum s b l δ y ^ 2 + WindowedSum s b l δ (y - c) ^ 2) / 2 := by
        refine integral_mono ?_ (((Fs_sq_int s b l δ).add h2).div_const 2) fun y => ?_
        · have : (fun y => WindowedSum s b l δ y * WindowedSum s b l δ (y - c)) =
              fun y => ∑ m ∈ s, ∑ n ∈ s, b m * b n * (ind (l m) δ y * ind (l n + c) δ y) := by
            funext y
            rw [WindowedSum, WindowedSum, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun n _ => ?_
            have : ind (l n + c) δ y = ind (l n) δ (y - c) := by
              simp only [ind_eq]; congr 1; apply propext; constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
            rw [this]; ring
          rw [this]
          exact integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hm m n
        · nlinarith [sq_nonneg (WindowedSum s b l δ y - WindowedSum s b l δ (y - c))]
    _ = ∫ y, WindowedSum s b l δ y ^ 2 := by
        rw [integral_div, integral_add (Fs_sq_int s b l δ) h2, integral_sub_right_eq_self (fun y => WindowedSum s b l δ y ^ 2) c]
        ring

theorem gaussian_double_sum_le_integral_windowedSum_sq (s : Finset ι) (b l : ι → ℝ) (hb : ∀ m, 0 ≤ b m) {T : ℝ} (hT : 0 < T) :
    ∑ m ∈ s, ∑ n ∈ s, b m * b n * Real.exp (-(T * (l m - l n)) ^ 2 / 4) ≤
      Real.exp 2 * (∑' k : ℤ, Real.exp (-|(k : ℝ)|)) * T * ∫ y, WindowedSum s b l (1 / T) y ^ 2 := by
  classical
  set f : ι × ι → ℤ := fun p => ⌊T * (l p.1 - l p.2)⌋
  set ks : Finset ℤ := (s ×ˢ s).image f ∪ (s ×ˢ s).image (fun p => f p + 1)
  set I := ∫ y, WindowedSum s b l (1 / T) y ^ 2
  have hI : 0 ≤ I := integral_nonneg fun y => sq_nonneg _
  have hp : ∀ (m n : ι) (k : ℤ), max 0 (1 - |T * (l m - l n) - k|) ≤
      T * ∫ y, ind (l m) (1 / T) y * ind (l n + k / T) (1 / T) y := by
    intro m n k
    refine max_le (mul_nonneg hT.le (integral_nonneg fun y => mul_nonneg (ind_nn _ _ _) (ind_nn _ _ _))) ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (sub_abs_le_integral_ind_mul_ind (l := l m) (l' := l n + k / T) (δ := 1 / T) (by positivity)) hT.le)
    have : T * (l m - l n) - k = T * (l m - (l n + k / T)) := by field_simp; ring
    rw [this, abs_mul, abs_of_pos hT]
    field_simp
  calc ∑ m ∈ s, ∑ n ∈ s, b m * b n * Real.exp (-(T * (l m - l n)) ^ 2 / 4)
      ≤ ∑ m ∈ s, ∑ n ∈ s, b m * b n * (Real.exp 2 * ∑ k ∈ ks, Real.exp (-|(k : ℝ)|) *
          (T * ∫ y, ind (l m) (1 / T) y * ind (l n + k / T) (1 / T) y)) := by
        refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn =>
          mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hb m) (hb n))
        have hmn : (m, n) ∈ s ×ˢ s := Finset.mem_product.2 ⟨hm, hn⟩
        refine (gauss_tri ks (Finset.mem_union_left _ (Finset.mem_image_of_mem f hmn))
          (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p => f p + 1) hmn))).trans ?_
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hp m n k) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp 2 * T * ∑ k ∈ ks, Real.exp (-|(k : ℝ)|) *
          ∑ m ∈ s, ∑ n ∈ s, b m * b n * ∫ y, ind (l m) (1 / T) y * ind (l n + k / T) (1 / T) y := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm (s := ks)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm (s := ks)]
        exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring
    _ ≤ Real.exp 2 * T * ∑ k ∈ ks, Real.exp (-|(k : ℝ)|) * I := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (sum_integral_ind_mul_ind_le_integral_sq s b l (1 / T) _) (Real.exp_pos _).le
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        have := sum_exp_int.sum_le_tsum ks fun k _ => (Real.exp_pos _).le
        calc _ ≤ Real.exp 2 * T * ((∑' k : ℤ, Real.exp (-|(k : ℝ)|)) * I) := by gcongr
          _ = _ := by ring

theorem gauss_int {T : ℝ} (hT : 0 < T) (c Δ : ℝ) :
    ‖∫ t : ℝ, cexp (-((t : ℂ) - c) ^ 2 / (T : ℂ) ^ 2) * cexp (-(t * Δ * I))‖ ≤
      Real.sqrt Real.pi * T * Real.exp (-(T * Δ) ^ 2 / 4) := by
  have h0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [← integral_add_right_eq_self _ c]
  have e : ∀ t : ℝ, cexp (-(((t + c : ℝ) : ℂ) - c) ^ 2 / (T : ℂ) ^ 2) * cexp (-(((t + c : ℝ) : ℂ) * Δ * I)) =
      cexp (((-(1 / T ^ 2) : ℝ) : ℂ) * (t : ℂ) ^ 2 + (-(Δ * I)) * t + (-(c * Δ * I))) := by
    intro t; rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  simp only [e]
  rw [integral_cexp_quadratic (by rw [ofReal_re]; exact neg_neg_of_pos (by positivity)), norm_mul, Complex.norm_exp]
  have e1 : (Real.pi : ℂ) / -((-(1 / T ^ 2) : ℝ) : ℂ) = ((Real.pi * T ^ 2 : ℝ) : ℂ) := by push_cast; field_simp
  have e2 : -(c * Δ * I : ℂ) - (-(Δ * I)) ^ 2 / (4 * ((-(1 / T ^ 2) : ℝ) : ℂ)) =
      ((-(T * Δ) ^ 2 / 4 : ℝ) : ℂ) + ((-(c * Δ) : ℝ) : ℂ) * I := by
    push_cast; field_simp; ring_nf; simp [I_sq]; ring
  rw [e1, e2, norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (Real.exp_pos _).le
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hT.le]

theorem gallagher_finite_sum_le (s : Finset ι) (a : ι → ℂ) (l : ι → ℝ) {T : ℝ} (hT : 0 < T) (t₀ : ℝ) :
    ∫ t in t₀..(t₀ + T), ‖∑ m ∈ s, a m * cexp (-(t * l m * I))‖ ^ 2 ≤
      Real.exp 1 * Real.sqrt Real.pi * T * ∑ m ∈ s, ∑ n ∈ s, ‖a m‖ * ‖a n‖ * Real.exp (-(T * (l m - l n)) ^ 2 / 4) := by
  set c := t₀ + T / 2
  set S : ℝ → ℂ := fun t => ∑ m ∈ s, a m * cexp (-(t * l m * I))
  set w : ℝ → ℝ := fun t => Real.exp (-(t - c) ^ 2 / T ^ 2)
  have h0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hcw : Continuous w := by fun_prop
  have hcS : Continuous S := by fun_prop
  have hwi : Integrable w := by
    have := (integrable_exp_neg_mul_sq (show 0 < 1 / T ^ 2 by positivity)).comp_sub_right c
    exact this.congr (Eventually.of_forall fun t => by simp [w, div_eq_inv_mul])
  have hb : ∀ t, ‖S t‖ ≤ ∑ m ∈ s, ‖a m‖ := fun t => (norm_sum_le _ _).trans (le_of_eq
    (Finset.sum_congr rfl fun m _ => by simp [Complex.norm_exp]))
  have hi : Integrable fun t => w t * ‖S t‖ ^ 2 :=
    hwi.mul_bdd (c := (∑ m ∈ s, ‖a m‖) ^ 2) (by fun_prop) (Eventually.of_forall fun t => by
      rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hb t) 2)
  have h1 : ∫ t in t₀..(t₀ + T), ‖S t‖ ^ 2 ≤ Real.exp 1 * ∫ t, w t * ‖S t‖ ^ 2 := by
    rw [← integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
    refine le_trans (setIntegral_mono_on ?_ (hi.const_mul _).integrableOn measurableSet_Ioc fun t ht => ?_)
      (setIntegral_le_integral (hi.const_mul _) (Eventually.of_forall fun t => by positivity))
    · exact (by fun_prop : Continuous fun t => ‖S t‖ ^ 2).integrableOn_Ioc
    · rw [← mul_assoc]
      refine le_mul_of_one_le_left (sq_nonneg _) ?_
      rw [show Real.exp 1 * w t = Real.exp (1 + -(t - c) ^ 2 / T ^ 2) from (Real.exp_add _ _).symm]
      refine Real.one_le_exp ?_
      have : (t - c) ^ 2 / T ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; obtain ⟨h, h'⟩ := ht; simp only [c] at *; nlinarith
      rw [neg_div]; linarith
  refine h1.trans ?_
  rw [mul_assoc (Real.exp 1), mul_assoc (Real.exp 1)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  let g : ι → ι → ℝ → ℂ := fun m n t =>
    cexp (-((t : ℂ) - c) ^ 2 / (T : ℂ) ^ 2) * cexp (-(t * ((l m - l n : ℝ) : ℂ) * I))
  have hgi : ∀ m n, Integrable (g m n) := by
    intro m n
    refine hwi.mono' (by fun_prop) (Eventually.of_forall fun t => le_of_eq ?_)
    simp only [g, w, norm_mul, Complex.norm_exp]
    norm_cast
    simp [neg_div]
  have e : ((∫ t, w t * ‖S t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, a m * (starRingEnd ℂ) (a n) * ∫ t, g m n t := by
    simp only [← integral_const_mul]
    simp only [← integral_finsetSum s fun n _ => (hgi _ n).const_mul _]
    rw [← integral_finsetSum s fun m _ => integrable_finsetSum _ fun n _ => (hgi m n).const_mul _,
      ← integral_complex_ofReal]
    congr 1
    funext t
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [g, w, map_mul, ← Complex.exp_conj]
    push_cast
    simp only [map_neg, map_mul, conj_ofReal, conj_I]
    rw [show cexp (-((t : ℂ) * ((l m : ℂ) - l n) * I)) = cexp (-(t * l m * I)) * cexp (-(t * l n * -I)) by
      rw [← Complex.exp_add]; congr 1; ring]
    ring
  calc ∫ t, w t * ‖S t‖ ^ 2 ≤ ‖((∫ t, w t * ‖S t‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]; exact le_abs_self _
    _ ≤ _ := by
        rw [e, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        refine (mul_le_mul_of_nonneg_left (gauss_int hT c _) (by positivity)).trans (le_of_eq ?_)
        ring

theorem tsum_int [Countable ι] {f : ι → ℝ → ℝ} (hi : ∀ m, Integrable (f m)) (h0 : ∀ y, Summable fun m => f m y)
    (h1 : Summable fun m => ∫ y, ‖f m y‖) : Integrable fun y => ∑' m, f m y := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter (Finset ι))) (f := fun s y => ∑ m ∈ s, f m y)
    (fun s => (integrable_finsetSum _ fun m _ => hi m).aestronglyMeasurable)
    (Eventually.of_forall fun y => (h0 y).hasSum), ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun y => enorm_tsum_le_tsum_enorm) ?_
  rw [lintegral_tsum fun m => (hi m).aestronglyMeasurable.enorm]
  simp only [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => integral_nonneg fun y => norm_nonneg _) h1]
  exact ENNReal.ofReal_lt_top

theorem gallagher : ArtinGalois.MeanValueTheory.Gallagher := by
  refine ⟨Real.exp 1 * Real.sqrt Real.pi * (Real.exp 2 * ∑' k : ℤ, Real.exp (-|(k : ℝ)|)), ?_⟩
  intro a T t₀ hT ha
  set K := Real.exp 1 * Real.sqrt Real.pi * (Real.exp 2 * ∑' k : ℤ, Real.exp (-|(k : ℝ)|))
  have hT0 : 0 < T := by linarith
  have hK : 0 ≤ K := by
    have h : 0 ≤ ∑' k : ℤ, Real.exp (-|(k : ℝ)|) := tsum_nonneg fun k => (Real.exp_pos _).le
    positivity
  set l : ℕ+ → ℝ := fun m => Real.log (m : ℕ)
  set b : ℕ+ → ℝ := fun m => ‖a m‖
  set F : ℝ → ℝ := fun y => ∑' m : ℕ+, b m * ind (l m) (1 / T) y
  have eF : (fun y => (∑' m : ℕ+, if y < Real.log (m : ℕ) ∧ Real.log (m : ℕ) ≤ y + 1 / T then ‖a m‖ else 0) ^ 2) =
      fun y => F y ^ 2 := by
    funext y; congr 1; refine tsum_congr fun m => ?_
    simp only [ind_eq, l, b]; split_ifs <;> simp
  rw [eF]
  have hs : ∀ y, Summable fun m => b m * ind (l m) (1 / T) y := fun y =>
    Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (ind_nn _ _ _))
      (fun m => mul_le_of_le_one_right (norm_nonneg _) (ind_le _ _ _)) ha
  have hFi : Integrable fun y => F y ^ 2 := by
    have h1 : Integrable F := by
      refine tsum_int (fun m => (ind_int _ _).const_mul _) hs ?_
      have : ∀ m : ℕ+, ∫ y, ‖b m * ind (l m) (1 / T) y‖ = b m * (1 / T) := by
        intro m
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ind_nn _ _ _), abs_of_nonneg (norm_nonneg (a m)), b]
        rw [integral_const_mul, ind, integral_indicator measurableSet_Ico, setIntegral_const, measureReal_def,
          Real.volume_Ico]
        rw [sub_sub_cancel, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
      simp only [this]
      exact ha.mul_right _
    simp only [sq]
    refine h1.mul_bdd (c := ∑' m, b m) h1.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (ind_nn _ _ _))]
    exact Summable.tsum_le_tsum (fun m => mul_le_of_le_one_right (norm_nonneg _) (ind_le _ _ _)) (hs y) ha
  have e : ∀ (t : ℝ) (m : ℕ+), ((m : ℕ) : ℂ) ^ (-(t * I)) = cexp (-(t * l m * I)) := by
    intro t m
    rw [cpow_def_of_ne_zero (by exact_mod_cast m.pos.ne'), ← natCast_log]
    congr 1; simp only [l]; ring
  simp only [e]
  refine le_of_tendsto (x := (atTop : Filter (Finset ℕ+))) (f := fun s : Finset ℕ+ =>
      ∫ t in t₀..(t₀ + T), ‖∑ m ∈ s, a m * cexp (-(t * l m * I))‖ ^ 2)
    (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (∑' m, b m) ^ 2) ?_ ?_ ?_ ?_)
    (Eventually.of_forall fun s => ?_)
  · exact Eventually.of_forall fun s => (by fun_prop : Continuous fun t : ℝ =>
      ‖∑ m ∈ s, a m * cexp (-(t * l m * I))‖ ^ 2).aestronglyMeasurable
  · refine Eventually.of_forall fun s => Eventually.of_forall fun t _ => ?_
    rw [norm_pow, norm_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_)) (ha.sum_le_tsum s fun m _ => norm_nonneg _)
    simp [b, Complex.norm_exp]
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t _ => ?_
    have : Summable fun m => a m * cexp (-(t * l m * I)) :=
      Summable.of_norm (ha.congr fun m => by simp [b, Complex.norm_exp])
    exact (this.hasSum.norm).pow 2
  · refine (gallagher_finite_sum_le s a l hT0 t₀).trans ?_
    refine (mul_le_mul_of_nonneg_left (gaussian_double_sum_le_integral_windowedSum_sq s b l (fun m => norm_nonneg _) hT0) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (integral_mono (Fs_sq_int s b l (1 / T)) hFi fun y =>
      pow_le_pow_left₀ (Finset.sum_nonneg fun m _ => mul_nonneg (norm_nonneg _) (ind_nn _ _ _))
        ((hs y).sum_le_tsum s fun m _ => mul_nonneg (norm_nonneg _) (ind_nn _ _ _)) 2)
      (show 0 ≤ K * T ^ 2 by positivity))
    simp only [K]; ring

end ArtinGaloisProofs.GallagherWindowSum

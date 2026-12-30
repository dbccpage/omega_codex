import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Statement

noncomputable section
open UpperHalfPlane EisensteinSeries Filter Topology

namespace PadicSections.GrothendieckTeichmullerTheory.R

def ComplexWeierstrassSummand (v : V) (l : Fin 2 → ℤ) (z : ℂ) : ℂ :=
  1 / (zz z v - 1 - 2 * (z * l 0 + l 1)) ^ 2 - 1 / (2 * (z * l 0 + l 1)) ^ 2

private lemma r_mul_max_le_norm (z : ℍ) (x0 x1 : ℝ) : r z * max |x0| |x1| ≤ ‖(x0 : ℂ) * (z : ℂ) + x1‖ := by
  set m := max |x0| |x1| with hm
  by_cases h0 : m = 0
  · rw [h0, mul_zero]; exact norm_nonneg _
  have hmpos : 0 < m := lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) (Ne.symm h0)
  have key : (x0 : ℂ) * z + x1 = (m : ℂ) * (((x0 / m : ℝ) : ℂ) * z + ((x1 / m : ℝ) : ℂ)) := by
    have : (m : ℂ) ≠ 0 := by exact_mod_cast h0
    push_cast; field_simp
  have hb : r z ≤ ‖((x0 / m : ℝ) : ℂ) * z + ((x1 / m : ℝ) : ℂ)‖ := by
    rcases le_total |x1| |x0| with h | h
    · have hx : m = |x0| := max_eq_left h
      apply auxbound1 z
      exact (by rw [div_pow, ← sq_abs x0, ← hx, div_self (pow_ne_zero 2 h0)] : (x0 / m) ^ 2 = 1).ge
    · have hx : m = |x1| := max_eq_right h
      apply auxbound2 z
      exact (by rw [div_pow, ← sq_abs x1, ← hx, div_self (pow_ne_zero 2 h0)] : (x1 / m) ^ 2 = 1).ge
  rw [key, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmpos.le]
  nlinarith [mul_le_mul_of_nonneg_right hb hmpos.le]

private lemma exists_pos_le_abs_sub_int (c : ℝ) (hc : ∀ n : ℤ, c ≠ n) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ n : ℤ, δ ≤ |c - n| := by
  have hfl := Int.floor_add_fract c
  have hf0 : 0 < Int.fract c := by
    rcases (Int.fract_nonneg c).lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← h, add_zero] at hfl; exact hfl.symm) (hc ⌊c⌋)
  have hf1 := Int.fract_lt_one c
  refine ⟨min (min (Int.fract c) (1 - Int.fract c)) (1 / 2),
    lt_min (lt_min hf0 (by linarith)) (by norm_num), min_le_right _ _, fun n => ?_⟩
  rcases le_or_gt n ⌊c⌋ with h | h
  · have h' : (n : ℝ) ≤ (⌊c⌋ : ℝ) := by exact_mod_cast h
    have e1 : min (min (Int.fract c) (1 - Int.fract c)) (1 / 2) ≤ Int.fract c :=
      (min_le_left _ _).trans (min_le_left _ _)
    exact le_abs.mpr (Or.inl (by linarith))
  · have h' : (⌊c⌋ : ℝ) + 1 ≤ n := by exact_mod_cast (Int.add_one_le_iff.mpr h)
    have e1 : min (min (Int.fract c) (1 - Int.fract c)) (1 / 2) ≤ 1 - Int.fract c :=
      (min_le_left _ _).trans (min_le_right _ _)
    exact le_abs.mpr (Or.inr (by linarith))

private lemma exists_pos_le_max_sub_of_not_pole (v : V) (hv : ¬ Pole v) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ l : Fin 2 → ℤ, δ ≤ max |v 0 / 2 - l 0| |(v 1 - 1) / 2 - l 1| := by
  simp only [Pole, Lat, not_forall, not_exists] at hv
  obtain ⟨k, hk⟩ := hv
  fin_cases k
  · obtain ⟨δ, hδ, hδ2, h⟩ := exists_pos_le_abs_sub_int (v 0 / 2) (fun n hn => hk n (by
      simp only [Fin.zero_eta, Fin.isValue, Pi.sub_apply, Matrix.cons_val_zero, sub_zero]
      push_cast; linarith))
    exact ⟨δ, hδ, hδ2, fun l => (h (l 0)).trans (le_max_left _ _)⟩
  · obtain ⟨δ, hδ, hδ2, h⟩ := exists_pos_le_abs_sub_int ((v 1 - 1) / 2) (fun n hn => hk n (by
      simp only [Fin.mk_one, Fin.isValue, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast; linarith))
    exact ⟨δ, hδ, hδ2, fun l => (h (l 1)).trans (le_max_right _ _)⟩

private lemma norm_int_pair_eq_max (l : Fin 2 → ℤ) : ‖l‖ = max |(l 0 : ℝ)| |(l 1 : ℝ)| := by
  rw [norm_eq_max_natAbs]
  simp [Nat.cast_natAbs]

private lemma div_mul_max_le_max_sub (c0 c1 δ l0 l1 : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (h : δ ≤ max |c0 - l0| |c1 - l1|) :
    δ / (2 * max |c0| |c1| + 1) * max |l0| |l1| ≤ max |c0 - l0| |c1 - l1| := by
  have hMc : 0 ≤ max |c0| |c1| := le_trans (abs_nonneg _) (le_max_left _ _)
  have hN0 : 0 ≤ max |l0| |l1| := le_trans (abs_nonneg _) (le_max_left _ _)
  have hsub : max |l0| |l1| - max |c0| |c1| ≤ max |c0 - l0| |c1 - l1| := by
    rw [sub_le_iff_le_add]
    apply max_le
    · have := abs_sub_abs_le_abs_sub l0 c0
      rw [abs_sub_comm] at this
      have := le_max_left |c0 - l0| |c1 - l1|
      have := le_max_left |c0| |c1|
      linarith
    · have := abs_sub_abs_le_abs_sub l1 c1
      rw [abs_sub_comm] at this
      have := le_max_right |c0 - l0| |c1 - l1|
      have := le_max_right |c0| |c1|
      linarith
  by_cases hN : max |l0| |l1| ≤ 2 * max |c0| |c1| + 1
  · refine le_trans ?_ h
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hN hδ.le
  · have hε : δ / (2 * max |c0| |c1| + 1) ≤ 1 / 2 :=
      (div_le_self hδ.le (by linarith)).trans hδ2
    calc δ / (2 * max |c0| |c1| + 1) * max |l0| |l1| ≤ 1 / 2 * max |l0| |l1| :=
          mul_le_mul_of_nonneg_right hε hN0
      _ ≤ _ := by linarith

private lemma norm_one_div_sq_sub_le (D W : ℂ) (s : ℝ) (hs : 0 < s) (hD : s ≤ ‖D‖) (hW : s ≤ ‖W‖) :
    ‖1 / D ^ 2 - 1 / W ^ 2‖ ≤ ‖D + W‖ * (2 / s ^ 3) := by
  have hp : 0 < ‖D‖ := hs.trans_le hD
  have hq : 0 < ‖W‖ := hs.trans_le hW
  have hD0 : D ≠ 0 := norm_pos_iff.mp hp
  have hW0 : W ≠ 0 := norm_pos_iff.mp hq
  have e : 1 / D ^ 2 - 1 / W ^ 2 = (D + W) * (W - D) / (D ^ 2 * W ^ 2) := by
    rw [div_sub_div _ _ (pow_ne_zero 2 hD0) (pow_ne_zero 2 hW0)]
    congr 1; ring
  rw [e, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ‖W - D‖ ≤ ‖W‖ + ‖D‖ := norm_sub_le _ _
  have h2 : s ^ 3 ≤ ‖D‖ ^ 2 * ‖W‖ := by
    calc s ^ 3 = s ^ 2 * s := by ring
      _ ≤ ‖D‖ ^ 2 * ‖W‖ := mul_le_mul (pow_le_pow_left₀ hs.le hD 2) hW hs.le (by positivity)
  have h3 : s ^ 3 ≤ ‖D‖ * ‖W‖ ^ 2 := by
    calc s ^ 3 = s * s ^ 2 := by ring
      _ ≤ ‖D‖ * ‖W‖ ^ 2 := mul_le_mul hD (pow_le_pow_left₀ hs.le hW 2) (by positivity) hp.le
  calc ‖W - D‖ * s ^ 3 ≤ (‖W‖ + ‖D‖) * s ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ‖W‖ * s ^ 3 + ‖D‖ * s ^ 3 := by ring
    _ ≤ ‖W‖ * (‖D‖ ^ 2 * ‖W‖) + ‖D‖ * (‖D‖ * ‖W‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 hq.le) (mul_le_mul_of_nonneg_left h3 hp.le)
    _ = 2 * (‖D‖ ^ 2 * ‖W‖ ^ 2) := by ring


private lemma differentiableAt_tsum_complexWeierstrassSummand (v : V) (hv : ¬ Pole v) (z0 : ℂ) (hz0 : 0 < z0.im) :
    DifferentiableAt ℂ (fun z => ∑' l : Fin 2 → ℤ, ComplexWeierstrassSummand v l z) z0 := by
  obtain ⟨δ, hδ, hδ2, hδl⟩ := exists_pos_le_max_sub_of_not_pole v hv
  set ρ := z0.im / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  set A := |z0.re| + ρ with hA
  set κ := r ⟨⟨A, ρ⟩, hρ0⟩ with hκ
  have hκ0 : 0 < κ := r_pos _
  set M := max |v 0 / 2| |(v 1 - 1) / 2| with hM
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  set ε := δ / (2 * M + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (div_le_self hδ.le (by linarith)).trans (by linarith)
  set Am := 2 * (M * (‖z0‖ + ρ) + M) with hAm
  have hlb : ∀ z ∈ Metric.ball z0 ρ, ∀ x0 x1 : ℝ,
      κ * max |x0| |x1| ≤ ‖(x0 : ℂ) * z + x1‖ := by
    intro z hz x0 x1
    have hd : ‖z - z0‖ < ρ := by simpa [dist_eq_norm] using hz
    have hre : |z.re - z0.re| ≤ ‖z - z0‖ := by simpa using Complex.abs_re_le_norm (z - z0)
    have him : |z.im - z0.im| ≤ ‖z - z0‖ := by simpa using Complex.abs_im_le_norm (z - z0)
    have him' := abs_lt.mp (him.trans_lt hd)
    have hzim : ρ < z.im := by linarith
    have hzim0 : 0 < z.im := hρ0.trans hzim
    have hreA : |z.re| ≤ A := by
      have := abs_sub_abs_le_abs_sub z.re z0.re
      linarith
    have hs : (⟨z, hzim0⟩ : ℍ) ∈ verticalStrip A ρ := (mem_verticalStrip_iff _ _ _).2 ⟨hreA, hzim.le⟩
    have h1 := r_mul_max_le_norm ⟨z, hzim0⟩ x0 x1
    calc κ * max |x0| |x1| ≤ r ⟨z, hzim0⟩ * max |x0| |x1| :=
          mul_le_mul_of_nonneg_right (r_lower_bound_on_verticalStrip _ hρ0 hs)
            (le_trans (abs_nonneg _) (le_max_left _ _))
      _ ≤ _ := h1
  have hnz : ∀ z ∈ Metric.ball z0 ρ, ‖z‖ ≤ ‖z0‖ + ρ := by
    intro z hz
    have hd : ‖z - z0‖ < ρ := by simpa [dist_eq_norm] using hz
    have := norm_sub_norm_le z z0
    linarith
  have eD : ∀ (z : ℂ) (l : Fin 2 → ℤ), zz z v - 1 - 2 * (z * l 0 + l 1) =
      2 * (((v 0 / 2 - l 0 : ℝ) : ℂ) * z + (((v 1 - 1) / 2 - l 1 : ℝ) : ℂ)) := by
    intro z l; simp only [zz]; push_cast; ring
  have eW : ∀ (z : ℂ) (l : Fin 2 → ℤ), 2 * (z * l 0 + l 1) =
      2 * (((l 0 : ℝ) : ℂ) * z + ((l 1 : ℝ) : ℂ)) := by
    intro z l; push_cast; ring
  have eS : ∀ (z : ℂ) (l : Fin 2 → ℤ),
      zz z v - 1 - 2 * (z * l 0 + l 1) + 2 * (z * l 0 + l 1) = 2 * (((v 0 / 2 : ℝ) : ℂ) * z + (((v 1 - 1) / 2 : ℝ) : ℂ)) := by
    intro z l; simp only [zz]; push_cast; ring
  have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hP : ∀ z ∈ Metric.ball z0 ρ, ∀ l : Fin 2 → ℤ,
      2 * κ * max |v 0 / 2 - l 0| |(v 1 - 1) / 2 - l 1| ≤ ‖zz z v - 1 - 2 * (z * l 0 + l 1)‖ := by
    intro z hz l
    rw [eD, norm_mul, hn2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlb z hz _ _) (by norm_num)
  have hQ : ∀ z ∈ Metric.ball z0 ρ, ∀ l : Fin 2 → ℤ,
      2 * κ * ‖l‖ ≤ ‖2 * (z * l 0 + l 1)‖ := by
    intro z hz l
    rw [eW, norm_mul, hn2, mul_assoc, norm_int_pair_eq_max]
    exact mul_le_mul_of_nonneg_left (hlb z hz _ _) (by norm_num)
  have hS : ∀ z ∈ Metric.ball z0 ρ, ∀ l : Fin 2 → ℤ,
      ‖zz z v - 1 - 2 * (z * l 0 + l 1) + 2 * (z * l 0 + l 1)‖ ≤ Am := by
    intro z hz l
    rw [eS, norm_mul, hn2, hAm]
    have e1 := norm_add_le (((v 0 / 2 : ℝ) : ℂ) * z) (((v 1 - 1) / 2 : ℝ) : ℂ)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at e1
    have e2 : |v 0 / 2| * ‖z‖ ≤ M * (‖z0‖ + ρ) :=
      mul_le_mul (le_max_left _ _) (hnz z hz) (norm_nonneg _) hM0
    have e3 : |(v 1 - 1) / 2| ≤ M := le_max_right _ _
    linarith
  have hPδ : ∀ z ∈ Metric.ball z0 ρ, ∀ l : Fin 2 → ℤ, 2 * κ * δ ≤ ‖zz z v - 1 - 2 * (z * l 0 + l 1)‖ :=
    fun z hz l => le_trans (mul_le_mul_of_nonneg_left (hδl l) (by positivity)) (hP z hz l)
  have hPε : ∀ z ∈ Metric.ball z0 ρ, ∀ l : Fin 2 → ℤ,
      2 * κ * ε * ‖l‖ ≤ ‖zz z v - 1 - 2 * (z * l 0 + l 1)‖ := by
    intro z hz l
    refine le_trans ?_ (hP z hz l)
    rw [mul_assoc, norm_int_pair_eq_max]
    exact mul_le_mul_of_nonneg_left (div_mul_max_le_max_sub _ _ δ _ _ hδ hδ2 (hδl l)) (by positivity)
  have hQε : ∀ z ∈ Metric.ball z0 ρ, ∀ l : Fin 2 → ℤ, 2 * κ * ε * ‖l‖ ≤ ‖2 * (z * l 0 + l 1)‖ := by
    intro z hz l
    refine le_trans ?_ (hQ z hz l)
    have : 0 ≤ 2 * κ * ‖l‖ := by positivity
    nlinarith
  have hrp : ∀ l : Fin 2 → ℤ, ‖l‖ ^ (-3 : ℝ) = 1 / ‖l‖ ^ 3 := by
    intro l
    rw [Real.rpow_neg (norm_nonneg _), one_div]
    norm_cast
  set C := Am * (2 / (2 * κ * ε) ^ 3) with hC
  set B := 1 / (2 * κ * δ) ^ 2 with hB
  have hsum : Summable (fun l : Fin 2 → ℤ => C * ‖l‖ ^ (-3 : ℝ) + if l = 0 then B else 0) :=
    ((summable_one_div_norm_rpow (k := 3) (by norm_num)).mul_left C).add
      (hasSum_ite_eq (0 : Fin 2 → ℤ) B).summable
  have hbd : ∀ (l : Fin 2 → ℤ) (z : ℂ), z ∈ Metric.ball z0 ρ →
      ‖ComplexWeierstrassSummand v l z‖ ≤ C * ‖l‖ ^ (-3 : ℝ) + if l = 0 then B else 0 := by
    intro l z hz
    by_cases hl : l = 0
    · subst hl
      have e0 : ComplexWeierstrassSummand v 0 z = 1 / (zz z v - 1 - 2 * (z * ((0 : Fin 2 → ℤ) 0 : ℂ) + ((0 : Fin 2 → ℤ) 1 : ℂ))) ^ 2 := by
        simp [ComplexWeierstrassSummand]
      rw [e0, if_pos rfl, norm_zero, Real.zero_rpow (by norm_num), mul_zero, zero_add, norm_div,
        norm_one, norm_pow, hB]
      have h := hPδ z hz 0
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h 2)
    · rw [if_neg hl, add_zero]
      have hl0 : 0 < ‖l‖ := norm_pos_iff.mpr hl
      have hs0 : 0 < 2 * κ * ε * ‖l‖ := by positivity
      have h := norm_one_div_sq_sub_le _ _ _ hs0 (hPε z hz l) (hQε z hz l)
      refine le_trans h ?_
      have e2 : 2 / (2 * κ * ε * ‖l‖) ^ 3 = 2 / (2 * κ * ε) ^ 3 * ‖l‖ ^ (-3 : ℝ) := by
        rw [hrp, mul_pow, div_mul_div_comm, mul_one]
      have hX := hS z hz l
      have hp : 0 ≤ 2 / (2 * κ * ε) ^ 3 * ‖l‖ ^ (-3 : ℝ) := by positivity
      rw [e2, hC]
      nlinarith
  have hdf : ∀ l : Fin 2 → ℤ, DifferentiableOn ℂ (ComplexWeierstrassSummand v l) (Metric.ball z0 ρ) := by
    intro l z hz
    have hD0 : zz z v - 1 - 2 * (z * l 0 + l 1) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hPδ z hz l))
    have hg : DifferentiableAt ℂ (fun z : ℂ => 1 / (2 * (z * (l 0 : ℂ) + l 1)) ^ 2) z := by
      by_cases hl : l = 0
      · have e : (fun z : ℂ => 1 / (2 * (z * (l 0 : ℂ) + l 1)) ^ 2) = fun _ => 0 := by
          funext w; simp [hl]
        rw [e]; exact differentiableAt_const _
      · have hW0 : 2 * (z * (l 0 : ℂ) + l 1) ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le (by have := norm_pos_iff.mpr hl; positivity) (hQε z hz l))
        exact (differentiableAt_const _).div
          ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 2 * (z * (l 0 : ℂ) + l 1)) z).pow 2)
          (pow_ne_zero 2 hW0)
    have hf : DifferentiableAt ℂ (fun z : ℂ => 1 / (zz z v - 1 - 2 * (z * (l 0 : ℂ) + l 1)) ^ 2) z :=
      (differentiableAt_const _).div
        ((by simp only [zz]; fun_prop : DifferentiableAt ℂ (fun z : ℂ => zz z v - 1 - 2 * (z * (l 0 : ℂ) + l 1)) z).pow 2)
        (pow_ne_zero 2 hD0)
    exact (hf.sub hg).differentiableWithinAt
  have hDiff : DifferentiableOn ℂ (fun z => ∑' l : Fin 2 → ℤ, ComplexWeierstrassSummand v l z) (Metric.ball z0 ρ) :=
    Complex.differentiableOn_tsum_of_summable_norm hsum hdf Metric.isOpen_ball hbd
  exact hDiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ0))

theorem differentiableOn_wp_ofComplex (v : V) (hv : ¬ Pole v) :
    DifferentiableOn ℂ (fun z : ℂ => wp (UpperHalfPlane.ofComplex z) v) {z | 0 < z.im} := by
  intro z0 hz0
  have hG := differentiableAt_tsum_complexWeierstrassSummand v hv z0 hz0
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have heq : (fun z : ℂ => wp (UpperHalfPlane.ofComplex z) v) =ᶠ[𝓝 z0]
      (fun z => ∑' l : Fin 2 → ℤ, ComplexWeierstrassSummand v l z) := by
    filter_upwards [hopen.mem_nhds hz0] with z hz
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    rfl
  exact (hG.congr_of_eventuallyEq heq).differentiableWithinAt

end PadicSections.GrothendieckTeichmullerTheory.R

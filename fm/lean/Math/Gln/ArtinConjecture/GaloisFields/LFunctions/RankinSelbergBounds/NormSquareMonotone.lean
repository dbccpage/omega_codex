import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.NormSquareMajorant
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.NormSquareSeriesBound
open ArtinGalois.AW ArtinGalois.AW.Places

variable {B : Places}

theorem bar_bar (p : B.P) : bar (bar p) = p := by
  unfold bar
  by_cases h : B.split p.1.1
  · simp [h]
    rfl
  · simp [h]

theorem term_le (a : B.P → ℂ) (hpos : ∀ p : B.P, 0 < nm p) {t s : ℝ} (hts : t ≤ s) (p : B.P) :
    ‖a p‖ ^ 2 * (nm p : ℝ) ^ (-(2 * s)) ≤ ‖a p‖ ^ 2 * (nm p : ℝ) ^ (-(2 * t)) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos p) (by linarith))
    (by positivity)

theorem normSq_shift_eq_tsum (a : B.P → ℂ) (hpos : ∀ p : B.P, 0 < nm p) (x : ℝ) :
    nsq (sh a (x : ℂ)) = ∑' p, ‖a p‖ ^ 2 * (nm p : ℝ) ^ (-(2 * x)) := by
  unfold nsq
  exact tsum_congr fun p => norm_sh_sq a x p (hpos p)

theorem pairing_shift_eq_normSq (a : B.P → ℂ) (hpos : ∀ p : B.P, 0 < nm p) (x : ℝ) :
    pr (sh a ((2 * x : ℝ) : ℂ)) (st a) = ((nsq (sh a (x : ℂ)) : ℝ) : ℂ) := by
  unfold pr
  rw [normSq_shift_eq_tsum a hpos x, Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  unfold sh st
  rw [bar_bar, mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul (‖a p‖ ^ 2),
    Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  ring

theorem norm_D (a : B.P → ℂ) (hpos : ∀ p : B.P, 0 < nm p) (x : ℝ) :
    ‖D (sh a ((2 * x : ℝ) : ℂ)) (st a)‖ = Real.exp (nsq (sh a (x : ℂ))) := by
  unfold D
  rw [pairing_shift_eq_normSq a hpos x, Complex.norm_exp, Complex.ofReal_re]

theorem norm_F (a : B.P → ℂ) (hpos : ∀ p : B.P, 0 < nm p) (F : ℂ → ℂ)
    (hF : ∀ z : ℂ, 0 < z.re → F z = z / (z + 1) * D (sh a z) (st a)) {x : ℝ} (hx : 0 < x) :
    ‖F ((2 * x : ℝ) : ℂ)‖ = 2 * x / (2 * x + 1) * Real.exp (nsq (sh a (x : ℂ))) := by
  rw [hF _ (by simp; linarith), norm_mul, norm_div, norm_D a hpos x]
  have h1 : ((2 * x : ℝ) : ℂ) + 1 = ((2 * x + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (by linarith)]

theorem normSq_shift_antitone (a : B.P → ℂ) (hpos : ∀ p : B.P, 0 < nm p) (F : ℂ → ℂ) (x₀ : ℝ) (hx₀ : -1 ≤ x₀) (hx₀' : x₀ < 0)
    (hFa : AnalyticOnNhd ℂ F {z | x₀ < z.re})
    (hF : ∀ z : ℂ, 0 < z.re → F z = z / (z + 1) * D (sh a z) (st a)) {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    nsq (sh a (x : ℂ)) ≤ nsq (sh a (y : ℂ)) := by
  have hx : 0 < x := lt_of_lt_of_le hy hyx
  by_cases hs : Summable fun p => ‖a p‖ ^ 2 * (nm p : ℝ) ^ (-(2 * y))
  · rw [normSq_shift_eq_tsum a hpos, normSq_shift_eq_tsum a hpos]
    exact (hs.of_nonneg_of_le (fun p => by positivity) (term_le a hpos hyx)).tsum_le_tsum
      (term_le a hpos hyx) hs
  · have hnn : 0 ≤ nsq (sh a (y : ℂ)) := tsum_nonneg fun _ => by positivity
    suffices h0 : nsq (sh a (x : ℂ)) = 0 by linarith
    have hzero : ∀ t : ℝ, 0 < t → t ≤ y → nsq (sh a (t : ℂ)) = 0 := by
      intro t ht hty
      rw [normSq_shift_eq_tsum a hpos]
      exact tsum_eq_zero_of_not_summable fun hs' =>
        hs (hs'.of_nonneg_of_le (fun p => by positivity) (term_le a hpos hty))
    let H : ℂ → ℂ := fun z => z / (z + 1)
    have hHa : AnalyticOnNhd ℂ H {z | x₀ < z.re} := by
      intro z hz
      have : z + 1 ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp only [Set.mem_ofPred_eq] at hz
        simp at this
        linarith
      exact analyticAt_id.div (analyticAt_id.add analyticAt_const) this
    have hconv : IsPreconnected {z : ℂ | x₀ < z.re} := (convex_halfSpace_re_gt x₀).isPreconnected
    have hmem : (y : ℂ) ∈ {z : ℂ | x₀ < z.re} := by simp; linarith
    have hfreq : ∃ᶠ z in 𝓝[≠] (y : ℂ), F z = H z := by
      have ht : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[<] y) (𝓝[≠] (y : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto y).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact fun h => (ne_of_lt hs) (Complex.ofReal_injective h)
      refine ht.frequently (Eventually.frequently ?_)
      filter_upwards [Ioo_mem_nhdsLT hy] with s hs
      have hs0 : 0 < s := hs.1
      rw [hF _ (by simpa using hs0)]
      have hD : D (sh a (s : ℂ)) (st a) = 1 := by
        have h2 := pairing_shift_eq_normSq a hpos (s / 2)
        rw [show (2 * (s / 2) : ℝ) = s by ring] at h2
        unfold D
        rw [h2, hzero (s / 2) (by linarith) (by linarith [hs.2])]
        simp
      rw [hD, mul_one]
    have heq := hFa.eqOn_of_preconnected_of_frequently_eq hHa hconv hmem hfreq
    have hx2 : ((2 * x : ℝ) : ℂ) ∈ {z : ℂ | x₀ < z.re} := by simp; linarith
    have h1 := heq hx2
    rw [hF _ (by simp; linarith)] at h1
    have hHne : ((2 * x : ℝ) : ℂ) / (((2 * x : ℝ) : ℂ) + 1) ≠ 0 := by
      apply div_ne_zero
      · exact Complex.ofReal_ne_zero.2 (by linarith)
      · intro h
        have := congrArg Complex.re h
        simp at this
        linarith
    have hD1 : D (sh a ((2 * x : ℝ) : ℂ)) (st a) = 1 := (mul_eq_left₀ hHne).1 h1
    have h3 := norm_D a hpos x
    rw [hD1, norm_one] at h3
    exact Real.exp_eq_one_iff _ |>.1 h3.symm

end ArtinGaloisProofs.NormSquareSeriesBound

import Gln.ArtinConjecture.GaloisFields.LFunctions.WickExpansion.LegsAsDerivatives
import Gln.ArtinConjecture.GaloisFields.LFunctions.WickExpansion.MeanCutExchange
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.A6Wick
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.A6Poly

theorem meanCutExchange : MeanValueTheory.MeanIntegralExchangeReduction := by
  rintro ⟨⟨hM, hMx, hP, -, hMe, -, -⟩, hE, hC, -⟩ B c W hW hB i M σ Y l a Θ hσ hY hl haS ha hΘ hsum f hf
  obtain ⟨hμ, hPi⟩ := hP B c W hB hW
  obtain ⟨hϑ, hmean⟩ := hMe B c W hB hW
  obtain ⟨hm1, -, hm3, -⟩ := hM B.toPlaces hB
  have hZ : 1 ≤ max 1 (Real.exp 1 * Y) := le_max_left _ _
  have hcut := compactLengthSpace_monotone W i (le_max_right 1 (Real.exp 1 * Y)) (cut_mem W i hM hMx hP hW hB hY a haS)
  have hfc := mul_mem_compactLengthSpace W hM hB i hf hcut
  obtain ⟨K, hK⟩ := hW.l32 (2 * |M|)
  obtain ⟨Kb, hKb⟩ : ∃ Kb, ∀ x ∈ {x : B.P → ℂ | ∀ p, ‖x p‖ ≤ 2 * |M| * (nm p : ℝ) ^ (-c.ϑ / 2)},
      ‖W.placewiseMean i f x‖ ≤ Kb := by
    refine ⟨|K| * W.integralLpNorm 2 f * l * Real.exp ((∑' p : B.P, (2 * |M|) ^ 2 * (nm p : ℝ) ^ (-2 : ℝ)) / 2),
      fun x hx => ?_⟩
    have hS := (hm3 2 one_lt_two).mul_left ((2 * |M|) ^ 2)
    have hle : ∀ p, ‖sh x ((1 : ℝ) : ℂ) p‖ ^ 2 ≤ (2 * |M|) ^ 2 * (nm p : ℝ) ^ (-2 : ℝ) := by
      intro p
      have hn : (2 : ℝ) ≤ nm p := by exact_mod_cast (hm1 p).2.2.2
      simp only [sh, norm_mul, Complex.norm_natCast_cpow_of_pos (placeNorm_pos₇ hM hB p), Complex.neg_re, Complex.ofReal_re]
      have h1 : ‖x p‖ ≤ 2 * |M| := (hx p).trans (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))
      rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add (by linarith), mul_pow, sq ((nm p : ℝ) ^ (-1 : ℝ))]
      gcongr
    have hs1 : Summable fun p => ‖sh x ((1 : ℝ) : ℂ) p‖ ^ 2 := hS.of_nonneg_of_le (fun p => by positivity) hle
    refine (((hK i).2 l hl f hf).2 x hx 1 zero_le_one hs1).trans ?_
    rw [Real.rpow_one]
    have hn : 0 ≤ W.integralLpNorm 2 f := compactNorm_nonneg W 2 f
    have hl0 : 0 ≤ l := by linarith
    refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
    · gcongr; exact le_abs_self K
    · refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by norm_num))
      exact hs1.tsum_le_tsum hle hS
  have hu := ((hK i).2 l hl f hf).1
  have hball : ∀ t, Θ + sh a (ln σ t) ∈ {x : B.P → ℂ | ∀ p, ‖x p‖ ≤ 2 * |M| * (nm p : ℝ) ^ (-c.ϑ / 2)} := by
    intro t p
    refine (norm_add_le _ _).trans ?_
    rw [norm_sh_ln hM hB]
    have h1 : M * (nm p : ℝ) ^ (-c.ϑ / 2) ≤ |M| * (nm p : ℝ) ^ (-c.ϑ / 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)
    linarith [ha p, hΘ p]
  let F : ℕ → ℝ → ℂ := fun T t => ker Y σ t * D (sh (part 0 (T : ℝ) a) (ln σ t)) (part 0 (T : ℝ) Θ) *
    G W i f (part 0 (T : ℝ) Θ + sh (part 0 (T : ℝ) a) (ln σ t))
  have hex : ∀ᶠ T : ℕ in atTop, Integrable (F T) ∧
      W.meanTr i (f * cut (QuadraticExpSeries fun p g => W.x i p g) a Y) T Θ = (2 * Real.pi : ℂ)⁻¹ * ∫ t, F T t := by
    obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp 1 * Y)
    filter_upwards [eventually_ge_atTop N] with T hT
    exact meanCutExchange_truncated W i hM hMx hE hC hB hY hσ a (part 0 (T : ℝ) Θ) T (hN.trans (by exact_mod_cast hT))
      (measurableBounded_of_mem_compactLengthSpace W i hf) (fin_part hM hB _ Θ)
  have hG : ∀ (T : ℕ) (t : ℝ), G W i f (part 0 (T : ℝ) Θ + sh (part 0 (T : ℝ) a) (ln σ t)) =
      W.meanTr i f T (Θ + sh a (ln σ t)) := by
    intro T t
    have e : part 0 (T : ℝ) Θ + sh (part 0 (T : ℝ) a) (ln σ t) = part 0 (T : ℝ) (Θ + sh a (ln σ t)) := by
      funext p
      simp only [part, sh, Pi.add_apply]
      split_ifs <;> simp
    simp only [G, TowerWithFamilies.meanTr, e]
  let S : ℝ := ∑' p, ‖sh a σ p * Θ (bar p)‖
  have hpt : ∀ (T : ℕ) t p, ‖sh (part 0 (T : ℝ) a) (ln σ t) p * part 0 (T : ℝ) Θ (bar p)‖ ≤ ‖sh a σ p * Θ (bar p)‖ := by
    intro T t p
    rw [norm_mul, norm_mul, norm_sh_ln hM hB]
    refine mul_le_mul ?_ (part_norm _ Θ _) (norm_nonneg _) (norm_nonneg _)
    simp only [sh, norm_mul]
    exact mul_le_mul_of_nonneg_right (part_norm _ a p) (norm_nonneg _)
  obtain ⟨hkc, hki⟩ := ker_int hC hY hσ
  have hlim : Tendsto (fun T : ℕ => ∫ t, F T t) atTop (𝓝 (∫ t : ℝ,
      ker Y σ t * D (sh a (ln σ t)) Θ * W.placewiseMean i f (Θ + sh a (ln σ t)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖ker Y σ t‖ * (Real.exp S * (1 + Kb)))
      (hex.mono fun T h => h.1.aestronglyMeasurable) ?_ (hki.norm.mul_const _) ?_
    · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with T hT
      refine Eventually.of_forall fun t => ?_
      simp only [F, norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
      · rw [D, Complex.norm_exp]
        refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
        have hs := hsum.of_nonneg_of_le (fun p => norm_nonneg _) (hpt T t)
        exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (hpt T t) hsum)
      · rw [hG]
        have h1 := hT _ (hball t)
        rw [dist_eq_norm, norm_sub_rev] at h1
        have h2 := norm_le_norm_add_norm_sub' (W.meanTr i f T (Θ + sh a (ln σ t))) (W.placewiseMean i f (Θ + sh a (ln σ t)))
        linarith [hKb _ (hball t)]
    · refine Eventually.of_forall fun t => ?_
      refine (tendsto_const_nhds.mul ?_).mul (by simp only [hG]; exact hu.tendsto_at (hball t))
      simp only [D, pr]
      refine (Complex.continuous_exp.tendsto _).comp (tendsto_tsum_of_dominated_convergence hsum (fun p => ?_) ?_)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [part_ev hM hB a p, part_ev hM hB Θ (bar p)] with T h1 h2
        simp only [sh, h1, h2]
      · exact Eventually.of_forall fun T p => hpt T t p
  have hL := ((hK i).2 _ (one_le_mul_of_one_le_of_one_le hl hZ) _ hfc).1.tendsto_at (x := Θ) fun p =>
    (hΘ p).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self M, abs_nonneg M]) (by positivity))
  exact tendsto_nhds_unique (hL.congr' (hex.mono fun T h => h.2)) (tendsto_const_nhds.mul hlim)

end ArtinGaloisProofs.A6Wick

theorem ArtinGalois.MeanValueTheory.wick_holds : ArtinGalois.MeanValueTheory.Wick := ArtinGaloisProofs.A6Wick.wick_main

theorem ArtinGalois.MeanValueTheory.meanCutExchange_holds : ArtinGalois.MeanValueTheory.MeanIntegralExchangeReduction := ArtinGaloisProofs.A6Wick.meanCutExchange

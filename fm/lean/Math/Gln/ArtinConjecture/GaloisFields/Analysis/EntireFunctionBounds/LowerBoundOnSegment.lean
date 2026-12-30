import Gln.ArtinConjecture.GaloisFields.Analysis.EntireFunctionBounds.MarkovInequality
import Gln.ArtinConjecture.GaloisFields.Analysis.EntireFunctionBounds.PoissonLowerBound
import Gln.ArtinConjecture.GaloisFields.Analysis.EntireFunctionBounds.ZeroFactorisation
set_option autoImplicit false
open MeasureTheory Metric Filter Topology Complex

namespace ArtinGaloisProofs.e_approx

noncomputable def K0 : ℝ := 19 + (2 + 19 * Real.log 6) / Real.log (12 / 11)

theorem lower {f : ℂ → ℂ} (hf : Differentiable ℂ f) {B c₀ : ℝ} (hB : 1 ≤ B) (hc₀ : 0 < c₀)
    (hbd : ∀ u ∈ closedBall (2 : ℂ) 3, ‖f u‖ ≤ B) (h2 : c₀ ≤ ‖f 2‖) :
    1 ≤ volume {t : ℝ | |t| ≤ 1 ∧ f (t * I) ≠ 0 ∧
      Real.exp (-(K0 * Real.log (B / c₀) + 2)) ≤ ‖f (t * I)‖} := by
  have h2ne : f 2 ≠ 0 := fun h => by rw [h, norm_zero] at h2; linarith
  have hc₀B : c₀ ≤ B := h2.trans (hbd 2 (mem_closedBall_self (by norm_num)))
  obtain ⟨s, g, E, hE, hsupp, hsU, hg, hg0, hfac⟩ := factor hf h2ne
  set d := MeromorphicOn.divisor f (closedBall (2 : ℂ) (11 / 4)) with hd
  have hdn : ∀ u, 0 ≤ d u := fun u => by
    exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      (fun z (_ : z ∈ closedBall (2 : ℂ) (11 / 4)) => hf.analyticAt z)) u
  set D : ℂ → ℝ := fun u => (d u : ℝ) with hDdef
  have hD : ∀ u, 0 ≤ D u := fun u => by simp only [hDdef]; exact_mod_cast hdn u
  set Lg := Real.log (B / c₀) with hLgdef
  have hLg : 0 ≤ Lg := Real.log_nonneg (by rw [le_div_iff₀ hc₀]; linarith)
  set n := ∑ u ∈ s, D u with hndef
  have hn0 : 0 ≤ n := Finset.sum_nonneg (fun u _ => hD u)
  set L := Real.log (12 / 11) with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hcount : n * L ≤ Lg := by
    have hj := AnalyticOnNhd.sum_divisor_le (c := (2 : ℂ)) (r := 11 / 4) (R := 3) (M := B) (f := f)
      (by norm_num) (by norm_num) hB (fun z _ => hf.analyticAt z) h2ne
      (fun z hz => hbd z (by
        have e : |(3 : ℝ)| = 3 := by norm_num
        rw [e] at hz
        exact sphere_subset_closedBall hz))
    have e1 : |(11 / 4 : ℝ)| = 11 / 4 := by norm_num
    have e2 : (3 : ℝ) / (11 / 4) = 12 / 11 := by norm_num
    rw [e1, e2] at hj
    have hfs : ∑ᶠ u, d u = ∑ u ∈ s, d u := by
      apply finsum_eq_sum_of_support_subset
      intro u hu
      by_contra hus
      exact hu (hsupp u hus)
    rw [← hd, hfs] at hj
    have hcast : ((∑ u ∈ s, d u : ℤ) : ℝ) = n := by rw [hndef]; push_cast; rfl
    rw [hcast] at hj
    have hlog2 : Real.log (B / ‖f 2‖) ≤ Lg := by
      apply Real.log_le_log (div_pos (by linarith) (norm_pos_iff.2 h2ne))
      exact div_le_div_of_nonneg_left (by linarith) hc₀ h2
    have := hj.trans (div_le_div_of_nonneg_right hlog2 hL.le)
    rwa [le_div_iff₀ hL] at this
  have hlogf : ∀ z ∈ closedBall (2 : ℂ) (5 / 2), z ∉ E ∪ ↑s →
      Real.log ‖f z‖ = ∑ u ∈ s, D u * Real.log ‖z - u‖ + Real.log ‖g z‖ ∧ f z ≠ 0 := by
    intro z hz hzE
    have hz' : z ∈ closedBall (2 : ℂ) (11 / 4) := closedBall_subset_closedBall (by norm_num) hz
    have hzE' : z ∉ E := fun h => hzE (Or.inl h)
    have hzs : ∀ u ∈ s, z - u ≠ 0 := fun u hu h0 => hzE (Or.inr (by
      have : z = u := by linear_combination h0
      rw [this]; exact hu))
    have hP : ∀ u ∈ s, ‖z - u‖ ^ (d u) ≠ 0 := fun u hu =>
      zpow_ne_zero _ (norm_ne_zero_iff.2 (hzs u hu))
    have hPn : ∏ u ∈ s, ‖z - u‖ ^ (d u) ≠ 0 := Finset.prod_ne_zero_iff.2 hP
    have hgz : ‖g z‖ ≠ 0 := norm_ne_zero_iff.2 (hg0 z hz')
    rw [hfac z hz' hzE', norm_mul, norm_prod]
    simp_rw [norm_zpow]
    refine ⟨?_, ?_⟩
    · rw [Real.log_mul hPn hgz, Real.log_prod hP]
      simp_rw [Real.log_zpow]
      rfl
    · exact mul_ne_zero (Finset.prod_ne_zero_iff.2 (fun u hu => zpow_ne_zero _ (hzs u hu))) (hg0 z hz')
  have hsn : ∀ u ∈ s, ‖u - 2‖ ≤ 11 / 4 := fun u hu => by
    have := hsU u hu; rwa [mem_closedBall, dist_eq_norm] at this
  have harm : ∀ w : ℂ, ‖w - 2‖ ≤ 9 / 4 → -19 * (Lg + n * Real.log 6) ≤ Real.log ‖g w‖ :=
    fun w hw => harm_lower s D (E ∪ ↑s) (hE.union s.finite_toSet) hD hsn
      (hg.mono (closedBall_subset_closedBall (by norm_num)))
      (fun z hz => hg0 z (closedBall_subset_closedBall (by norm_num) hz))
      (fun z hz hzE => (hlogf z hz hzE).1) (fun z _ => hf.analyticAt z) hB hc₀ hc₀B
      (fun z hz => hbd z (closedBall_subset_closedBall (by norm_num) (sphere_subset_closedBall hz)))
      h2 hw
  set lam := 2 * n + 2 with hlamdef
  have hlam : 0 < lam := by linarith
  set Bad := {t : ℝ | lam ≤ ∑ u ∈ s, D u * phi (t - u.im)} ∩ Set.Icc (-1) 1 with hBad
  have hBad1 : volume Bad ≤ 1 := by
    refine (markov s D hD lam hlam).trans ?_
    rw [ENNReal.ofReal_le_one, div_le_one hlam]
    linarith
  set T0 : Set ℝ := ((fun t : ℝ => (t : ℂ) * I) ⁻¹' (E ∪ ↑s)) ∪ ((fun u : ℂ => u.im) '' ↑s) with hT0
  have hT0f : T0.Finite := by
    apply Set.Finite.union
    · apply Set.Finite.preimage _ (hE.union s.finite_toSet)
      intro a _ b _ hab
      have := mul_right_cancel₀ Complex.I_ne_zero hab
      exact_mod_cast this
    · exact s.finite_toSet.image _
  have hT0z : volume T0 = 0 := hT0f.measure_zero _
  have hsub : Set.Icc (-1 : ℝ) 1 \ (Bad ∪ T0) ⊆ {t : ℝ | |t| ≤ 1 ∧ f (t * I) ≠ 0 ∧
      Real.exp (-(K0 * Real.log (B / c₀) + 2)) ≤ ‖f (t * I)‖} := by
    intro t ⟨ht, hnot⟩
    have htB : t ∉ Bad := fun h => hnot (Or.inl h)
    have htT : t ∉ T0 := fun h => hnot (Or.inr h)
    have htE : (t : ℂ) * I ∉ E ∪ ↑s := fun h => htT (Or.inl h)
    have htim : ∀ u ∈ s, t ≠ u.im := fun u hu h => htT (Or.inr ⟨u, hu, h.symm⟩)
    have hwn : ‖(t : ℂ) * I - 2‖ ≤ 9 / 4 := by
      have h1 : ‖(t : ℂ) * I - 2‖ ^ 2 = 4 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have := abs_le.2 ht
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_nonneg t, sq_abs t]
      nlinarith [norm_nonneg ((t : ℂ) * I - 2)]
    have hwb : (t : ℂ) * I ∈ closedBall (2 : ℂ) (5 / 2) := by
      rw [mem_closedBall, dist_eq_norm]; linarith
    obtain ⟨hlog, hne⟩ := hlogf _ hwb htE
    have hG : ∑ u ∈ s, D u * phi (t - u.im) < lam := by
      by_contra hc
      exact htB ⟨not_lt.1 hc, ht⟩
    have hS : -(∑ u ∈ s, D u * phi (t - u.im)) ≤ ∑ u ∈ s, D u * Real.log ‖(t : ℂ) * I - u‖ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro u hu
      have := mul_le_mul_of_nonneg_left (log_ge_neg_phi t u (htim u hu)) (hD u)
      linarith
    have hgw := harm _ hwn
    have hnL : n * (2 + 19 * Real.log 6) ≤ (2 + 19 * Real.log 6) / L * Lg := by
      have hc : 0 ≤ 2 + 19 * Real.log 6 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num); linarith
      have := mul_le_mul_of_nonneg_left hcount (div_nonneg hc hL.le)
      have e : (2 + 19 * Real.log 6) / L * (n * L) = n * (2 + 19 * Real.log 6) := by
        field_simp
      linarith
    have hK : K0 * Lg = 19 * Lg + (2 + 19 * Real.log 6) / L * Lg := by
      rw [K0, ← hLdef]; ring
    have hfin : -(K0 * Real.log (B / c₀) + 2) ≤ Real.log ‖f ((t : ℂ) * I)‖ := by
      rw [← hLgdef, hK, hlog]
      nlinarith
    refine ⟨abs_le.2 ht, hne, ?_⟩
    rw [← Real.exp_log (norm_pos_iff.2 hne)]
    exact Real.exp_le_exp.2 hfin
  have hIcc : volume (Set.Icc (-1 : ℝ) 1) = 2 := by
    rw [Real.volume_Icc]; norm_num
  have hU : volume (Bad ∪ T0) ≤ 1 := by
    refine (measure_union_le _ _).trans ?_
    rw [hT0z, add_zero]; exact hBad1
  calc (1 : ENNReal) = 2 - 1 := (ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top (by norm_num)).symm
    _ ≤ volume (Set.Icc (-1 : ℝ) 1) - volume (Bad ∪ T0) := by
        rw [hIcc]; exact tsub_le_tsub_left hU 2
    _ ≤ volume (Set.Icc (-1 : ℝ) 1 \ (Bad ∪ T0)) := le_measure_sdiff
    _ ≤ _ := measure_mono hsub

end ArtinGaloisProofs.e_approx

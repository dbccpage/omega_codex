import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffEquations.CompactSupport
set_option autoImplicit false
open Complex Filter Topology
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.FirstCutoffEquation
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation

def sC (x : ℝ) : ℂ := (Real.smoothTransition x : ℂ)

theorem sC_smooth : ContDiff ℝ ∞ sC := ofRealCLM.contDiff.comp Real.smoothTransition.contDiff

theorem sC_bdd (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedDeriv k sC x‖ ≤ C := by
  have hc : Continuous (iteratedDeriv k sC) := sC_smooth.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C₁ 1, le_trans zero_le_one (le_max_right _ _), fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact le_trans (hC₁ x hx) (le_max_left _ _)
  rcases k with _ | k
  · simp only [iteratedDeriv_zero, sC, norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact le_trans (Real.smoothTransition.le_one x) (le_max_right _ _)
  · simp only [Set.mem_Icc, not_and_or, not_le] at hx
    have : ∃ c : ℂ, sC =ᶠ[𝓝 x] fun _ => c := by
      rcases hx with h | h
      · refine ⟨0, ?_⟩
        filter_upwards [Iio_mem_nhds h] with y hy
        simp [sC, Real.smoothTransition.zero_of_nonpos (le_of_lt hy)]
      · refine ⟨1, ?_⟩
        filter_upwards [Ioi_mem_nhds h] with y hy
        simp [sC, Real.smoothTransition.one_of_one_le (le_of_lt hy)]
    obtain ⟨c, hc'⟩ := this
    rw [hc'.iteratedDeriv_eq, iteratedDeriv_const]
    simp only [Nat.add_one_ne_zero, if_false, norm_zero]
    exact le_trans zero_le_one (le_max_right _ _)

theorem sC_bdd_all (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ r, ∀ x, ‖iteratedDeriv k sC x‖ ≤ C := by
  choose C hC0 hC using sC_bdd
  refine ⟨1 + ∑ k ∈ Finset.range (r + 1), C k, by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range (r + 1)) => hC0 k
    linarith, fun k hk x => ?_⟩
  have h1 := hC k x
  have h2 : C k ≤ ∑ k ∈ Finset.range (r + 1), C k :=
    Finset.single_le_sum (fun k _ => hC0 k) (Finset.mem_range.2 (by omega))
  linarith

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

theorem ηP_split (x : ℝ) (hx : 0 ≤ x * ArtinGalois.A9.lX W i) (ρ : ℝ) :
    (fun ν => ArtinGalois.A9.ηP W i x (ν + ρ)) =
      fun ν => (-1 : ℂ) + (sC (ν + (ρ + 1)) + sC ((1 + x * ArtinGalois.A9.lX W i - ρ) - ν)) := by
  funext ν
  simp only [ArtinGalois.A9.ηP, sC, η₀]
  by_cases h : ν + ρ ≤ x * ArtinGalois.A9.lX W i
  · rw [st_one (1 - (ν + ρ - x * ArtinGalois.A9.lX W i)) (by linarith),
      st_one (1 + x * ArtinGalois.A9.lX W i - ρ - ν) (by linarith)]
    push_cast; ring_nf
  · push Not at h
    rw [st_one (ν + ρ + 1) (by linarith), st_one (ν + (ρ + 1)) (by linarith)]
    push_cast; ring_nf

theorem ηP_deriv_bdd (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (i : W.Fam) (x : ℝ), 0 ≤ x * ArtinGalois.A9.lX W i → ∀ ρ : ℝ, ∀ k ≤ r, ∀ ν,
    ‖iteratedDeriv k (fun ν => ArtinGalois.A9.ηP W i x (ν + ρ)) ν‖ ≤ 2 * C := by
  obtain ⟨C, hC1, hC⟩ := sC_bdd_all r
  refine ⟨C, hC1, fun i x hx ρ k hk ν => ?_⟩
  rw [ηP_split W i x hx ρ]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp only [iteratedDeriv_zero]
    have a1 := hC 0 (Nat.zero_le _) (ν + (ρ + 1))
    have a2 := hC 0 (Nat.zero_le _) ((1 + x * ArtinGalois.A9.lX W i - ρ) - ν)
    simp only [iteratedDeriv_zero] at a1 a2
    have hb1 : ‖sC (ν + (ρ + 1))‖ ≤ 1 := by
      simp only [sC, norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    have hb2 : ‖sC ((1 + x * ArtinGalois.A9.lX W i - ρ) - ν)‖ ≤ 1 := by
      simp only [sC, norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    have hsum : (-1 : ℂ) + (sC (ν + (ρ + 1)) + sC ((1 + x * ArtinGalois.A9.lX W i - ρ) - ν)) =
        (sC (ν + (ρ + 1)) - 1) + sC ((1 + x * ArtinGalois.A9.lX W i - ρ) - ν) := by ring
    rw [hsum]
    have hb3 : ‖sC (ν + (ρ + 1)) - 1‖ ≤ 1 := by
      simp only [sC]
      rw [show ((Real.smoothTransition (ν + (ρ + 1)) : ℂ) - 1) = ((Real.smoothTransition (ν + (ρ + 1)) - 1 : ℝ) : ℂ) by
        push_cast; ring, norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [Real.smoothTransition.le_one (ν + (ρ + 1))])]
      linarith [Real.smoothTransition.nonneg (ν + (ρ + 1))]
    calc _ ≤ ‖sC (ν + (ρ + 1)) - 1‖ + ‖sC ((1 + x * ArtinGalois.A9.lX W i - ρ) - ν)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hb3 hb2
      _ ≤ 2 * C := by linarith
  · rw [iteratedDeriv_const_add hpos]
    have d1 : ContDiff ℝ k (fun ν : ℝ => sC (ν + (ρ + 1))) :=
      (sC_smooth.comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast le_top)
    have d2 : ContDiff ℝ k (fun ν : ℝ => sC ((1 + x * ArtinGalois.A9.lX W i - ρ) - ν)) :=
      (sC_smooth.comp (contDiff_const.sub contDiff_id)).of_le (by exact_mod_cast le_top)
    rw [iteratedDeriv_fun_add d1.contDiffAt d2.contDiffAt]
    rw [iteratedDeriv_comp_add_const k sC (ρ + 1), iteratedDeriv_comp_const_sub k sC]
    calc _ ≤ ‖iteratedDeriv k sC (ν + (ρ + 1))‖ + ‖(-1 : ℝ) ^ k • iteratedDeriv k sC ((1 + x * ArtinGalois.A9.lX W i - ρ) - ν)‖ :=
          norm_add_le _ _
      _ ≤ C + C := by
          refine add_le_add (hC k hk _) ?_
          rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hC k hk _
      _ = 2 * C := by ring

end ArtinGaloisProofs.FirstCutoffEquation

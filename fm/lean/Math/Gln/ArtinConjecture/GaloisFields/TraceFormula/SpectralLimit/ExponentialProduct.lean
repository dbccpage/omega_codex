import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.Integrability
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSideMean
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

section lengthTruncatedExponential
variable {B : Base} (W : TowerWithFamilies B)

theorem exists_wsum_etaW_eq_finsetSum (hB : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) (Y : ℝ) (hY : 0 < Y) :
    ∃ S : Finset (B.P →₀ ℕ), ∀ a g, weightedMonomialSum W i a (cutoffWeight Y) g = ∑ μ ∈ S, (cutoffWeight Y μ : ℂ) * (mono a μ * cfn W i μ g) := by
  have hfin := ((ArtinGalois.MeanValueTheory.basicEstimates_holds.1.1 B.toPlaces hB).2.1 (Real.exp 1 * Y)).2
  refine ⟨hfin.toFinset, fun a g => ?_⟩
  unfold weightedMonomialSum
  refine tsum_eq_sum fun μ hμ => ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hμ
  rw [cutoffWeight_eq_zero Y hY μ hμ]; simp

theorem mono_scaledShiftDatum_diff (hB : B.toPlaces.HasBoundedNormMultiplicity) {m : ℕ} (d : Fin m → B.P → ℂ) (c : ℂ) (u : Fin m → ℂ) (k : Fin m)
    (μ : B.P →₀ ℕ) : Differentiable ℂ fun z => mono (scaledShiftDatum d c (Function.update u k z)) μ := by
  unfold mono Finsupp.prod
  exact Differentiable.fun_finsetProd fun p _ => (scaledShiftDatum_diff hB d c u k p).pow _

theorem mono_scaledShiftDatum_cont (hB : B.toPlaces.HasBoundedNormMultiplicity) {m : ℕ} (d : Fin m → B.P → ℂ) (c : ℂ) (μ : B.P →₀ ℕ) :
    Continuous fun u : Fin m → ℂ => mono (scaledShiftDatum d c u) μ := by
  unfold mono Finsupp.prod
  exact continuous_finset_prod _ fun p _ => (scaledShiftDatum_cont hB d c p).pow _

theorem asaiProduct_mul_truncation_differentiableOn (hB : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) {m : ℕ} (d : Fin m → B.P → ℂ) (Kd : ℝ) (hKd : 0 ≤ Kd)
    (hd : ∀ a p, ‖d a p‖ ≤ Kd) (Nx : ℝ) (hx : ∀ p g, ‖W.x i p g‖ ≤ Nx) (Y : ℝ) (hY : 0 < Y) (g : W.K) :
    (∃ CE, ∀ u : Fin m → ℂ, (∀ a, 2 ≤ (u a).re) →
      ‖Apm 1 (scaledShiftDatum d 1 u) * weightedMonomialSum W i (scaledShiftDatum d 1 u) (cutoffWeight Y) g‖ ≤ CE) ∧
    ContinuousOn (fun u => Apm 1 (scaledShiftDatum d 1 u) * weightedMonomialSum W i (scaledShiftDatum d 1 u) (cutoffWeight Y) g) {u | ∀ a, 2 ≤ (u a).re} ∧
    ∀ (u : Fin m → ℂ) (k : Fin m), (∀ a, 2 ≤ (u a).re) →
      DifferentiableOn ℂ (fun z => Apm 1 (scaledShiftDatum d 1 (Function.update u k z)) *
        weightedMonomialSum W i (scaledShiftDatum d 1 (Function.update u k z)) (cutoffWeight Y) g) {z : ℂ | 3 / 2 < z.re} := by
  obtain ⟨⟨Ca, hCa⟩, hAc, hAd⟩ := asaiProduct_bounded_continuous_differentiableOn hB d Kd hKd hd 1 (3 / 2) (by norm_num)
  obtain ⟨S, hS⟩ := exists_wsum_etaW_eq_finsetSum W hB i Y hY
  set M := max ((m : ℝ) * Kd) Nx
  obtain ⟨Ks, hKs0, hKs⟩ := sum_bound B.toPlaces hB M 2 (1 / 2) (by norm_num) (by norm_num)
  have hu2 : ∀ u : Fin m → ℂ, (∀ a, 2 ≤ (u a).re) → ∀ a, (3 / 2 : ℝ) ≤ ((1 : ℂ) * u a).re := by
    intro u hu a; simp only [one_mul]; linarith [hu a]
  refine ⟨⟨Ca * (Ks * (1 / 2 : ℝ) ^ (-(2 - 1 - 1 / 2 : ℝ))), fun u hu => ?_⟩, ?_, fun u k hu => ?_⟩
  · rw [norm_mul]
    refine mul_le_mul (hCa u (hu2 u hu)) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hCa u (hu2 u hu)))
    rw [hS]
    refine (norm_sum_le _ _).trans ?_
    have hle : ∀ μ ∈ S, ‖(cutoffWeight Y μ : ℂ) * (mono (scaledShiftDatum d 1 u) μ * cfn W i μ g)‖ ≤ ‖mono (scaledShiftDatum d 1 u) μ * cfn W i μ g‖ := by
      intro μ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffWeight_nonneg_and_le_one Y μ).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoffWeight_nonneg_and_le_one Y μ).2
    refine (Finset.sum_le_sum hle).trans ?_
    refine hKs (fun p => W.x i p g) (scaledShiftDatum d 1 u) (fun p => (hx p g).trans (le_max_right _ _)) (fun p => ?_) (1 / 2)
      (by norm_num) S (fun μ _ => ?_)
    · refine (scaledShiftDatum_norm hB d Kd hd 1 u 2 (fun a => by simpa using hu a) p).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have : (1 : ℝ) ≤ len μ := by exact_mod_cast len_pos hB μ
      linarith
  · refine ContinuousOn.mul (hAc.mono fun u hu a => hu2 u hu a) ?_
    have e : (fun u => weightedMonomialSum W i (scaledShiftDatum d 1 u) (cutoffWeight Y) g) = fun u =>
        ∑ μ ∈ S, (cutoffWeight Y μ : ℂ) * (mono (scaledShiftDatum d 1 u) μ * cfn W i μ g) := by funext u; rw [hS]
    rw [e]
    exact (continuous_finset_sum _ fun μ _ => continuous_const.mul
      ((mono_scaledShiftDatum_cont hB d 1 μ).mul continuous_const)).continuousOn
  · refine DifferentiableOn.mul ((hAd u k fun a _ => hu2 u hu a).mono fun z hz => by simpa using hz) ?_
    have e : (fun z => weightedMonomialSum W i (scaledShiftDatum d 1 (Function.update u k z)) (cutoffWeight Y) g) = fun z =>
        ∑ μ ∈ S, (cutoffWeight Y μ : ℂ) * (mono (scaledShiftDatum d 1 (Function.update u k z)) μ * cfn W i μ g) := by
      funext z; rw [hS]
    rw [e]
    exact (Differentiable.fun_sum fun μ _ => (differentiable_const _).mul
      ((mono_scaledShiftDatum_diff hB d 1 u k μ).mul (differentiable_const _))).differentiableOn

end lengthTruncatedExponential

section member
variable {B : Base} (W : TowerWithFamilies B)

theorem norm_tracePower_div_sqrt_deg_le (i : W.Fam) (g : W.K) (Nx : ℝ) (hx : ∀ p, ‖W.x i p g‖ ≤ Nx) (p : B.P) :
    ‖W.tracePowerAtPrime i p g / (Real.sqrt (deg p) : ℂ)‖ ≤ Nx + 1 := by
  have e : W.tracePowerAtPrime i p g / (Real.sqrt (deg p) : ℂ) = W.x i p g + mu p * 1 / (Real.sqrt (deg p) : ℂ) := by
    unfold TowerWithFamilies.x; ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hx p) ((mu_term_le 1 p).trans (by simp)))

theorem prod_exp_tsum (hB : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) (g : W.K) {m : ℕ} (d : Fin m → B.P → ℂ) (c : ℂ)
    (u : Fin m → ℂ) (Kd : ℝ) (hd : ∀ a p, ‖d a p‖ ≤ Kd) (σ : ℝ) (hσ : 1 < σ) (hu : ∀ a, σ ≤ (c * u a).re)
    (Nx : ℝ) (hx : ∀ p, ‖W.x i p g‖ ≤ Nx) :
    ∏ a, exp (∑' p, sh (d a) (c * u a) p * (W.tracePowerAtPrime i p g / (Real.sqrt (deg p) : ℂ))) =
      Apm 1 (scaledShiftDatum d c u) * W.NormalizedExponentialFunction i (scaledShiftDatum d c u) g := by
  have hsn := summable_primeNorm_rpow_neg_of_one_lt hB σ hσ
  have hsb : Summable fun p => ‖scaledShiftDatum d c u p‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (scaledShiftDatum_norm hB d Kd hd c u σ hu) (hsn.mul_left _)
  rw [Apm_one_mul_Vf_eq_exp W i g _ hsb Nx hx, ← Complex.exp_sum]
  congr 1
  have hsa : ∀ a ∈ (Finset.univ : Finset (Fin m)),
      Summable fun p => sh (d a) (c * u a) p * (W.tracePowerAtPrime i p g / (Real.sqrt (deg p) : ℂ)) := by
    intro a _
    refine Summable.of_norm_bounded ((hsn.mul_left Kd).mul_right (Nx + 1)) fun p => ?_
    rw [norm_mul, norm_sh hB]
    refine mul_le_mul ?_ (norm_tracePower_div_sqrt_deg_le W i g Nx hx p) (norm_nonneg _) ?_
    · refine mul_le_mul (hd a p) (primeNorm_rpow_neg_antitone hB p (hu a)) (by positivity) ((norm_nonneg _).trans (hd a p))
    · exact mul_nonneg ((norm_nonneg _).trans (hd a p)) (by positivity)
  rw [← Summable.tsum_finsetSum hsa]
  refine tsum_congr fun p => ?_
  rw [← Finset.sum_mul]; congr 1

end member

end ArtinGaloisProofs.SpectralSideMean

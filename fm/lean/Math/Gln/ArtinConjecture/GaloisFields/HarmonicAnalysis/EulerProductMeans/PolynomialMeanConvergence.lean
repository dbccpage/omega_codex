import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.MonomialMeanCauchy
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base} (W : TowerWithFamilies B)

theorem isProbabilityMeasure_productHaar [∀ v, IsProbabilityMeasure (W.hμ v)] : IsProbabilityMeasure W.μK := by
  unfold TowerWithFamilies.μK; infer_instance

theorem integrable_mul_truncated_eulerProduct [∀ v, IsProbabilityMeasure (W.hμ v)] (hAx : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) (f : W.K → ℂ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ g, ‖f g‖ ≤ C) (t : ℕ) (a : B.P → ℂ) :
    Integrable (fun g => f g * W.NormalizedExponentialFunction i (part 0 t a) g) W.μK := by
  haveI := isProbabilityMeasure_productHaar W
  obtain ⟨C', hC'⟩ := exists_norm_Vf_le W i _ (part_finite hAx a t)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  exact Integrable.of_bound (hf.mul (measurable_eulerProduct₂ W i _ (part_finite hAx a t))).aestronglyMeasurable (C * C')
    (Eventually.of_forall fun g => by
      rw [norm_mul]; exact mul_le_mul (hC g) (hC' g) (norm_nonneg _) hC0)

theorem tendstoUniformlyOn_truncatedMean_of_boundedLength [∀ v, IsProbabilityMeasure (W.hμ v)] (hAx : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam)
    (s : Set (B.P → ℂ)) (ε : B.V → ℝ) (hε0 : ∀ v, 0 ≤ ε v) (hεs : Summable ε)
    (hb : ∀ (t : ℕ) v, ∀ a ∈ s, ‖∫ h, LocalGroupFactor W i v (part 0 t a) h ∂W.hμ v - 1‖ ≤ ε v)
    (A : B.V → ℝ) (hA : ∀ v (t : ℕ), ∀ a ∈ s, ∀ h, ‖LocalGroupFactor W i v (part 0 t a) h‖ ≤ A v)
    (hcau : ∀ v, ∀ δ > 0, ∃ T : ℕ, ∀ t ≥ T, ∀ t' ≥ T, ∀ a ∈ s, ∀ h,
      ‖LocalGroupFactor W i v (part 0 t a) h - LocalGroupFactor W i v (part 0 t' a) h‖ ≤ δ)
    (l : ℝ) (f : W.K → ℂ) (hf : f ∈ W.LenK i l) :
    TendstoUniformlyOn (fun t a => W.meanTr i f t a) (W.placewiseMean i f) atTop s := by
  suffices h : Measurable f ∧ (∃ C, ∀ g, ‖f g‖ ≤ C) ∧
      UniformCauchySeqOn (fun t a => W.meanTr i f t a) atTop s from ucs_tendsto _ s h.2.2
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, -, -, rfl⟩ := hf
    refine ⟨?_, ⟨∏ p ∈ μ.support, ((W.N : ℝ) + 1) ^ μ p, fun g => ?_⟩,
      mono_cauchy W hAx i s ε hε0 hεs hb A hA hcau μ⟩
    · unfold mono Finsupp.prod
      exact Finset.measurable_prod _ fun p _ => (x_meas' W i p).pow_const _
    · unfold mono Finsupp.prod
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ArtinGaloisProofs.A6Poly.x_norm W i p g) _
  | zero =>
    refine ⟨measurable_const, ⟨0, fun g => by simp⟩, ?_⟩
    have e : (fun (t : ℕ) a => W.meanTr i 0 t a) = fun t a => 0 := by
      funext t a; simp [TowerWithFamilies.meanTr]
    rw [e, Metric.uniformCauchySeqOn_iff]
    exact fun δ hδ => ⟨0, fun m _ n _ a _ => by simpa using hδ⟩
  | add f f' _ _ ihf ihf' =>
    obtain ⟨m1, ⟨C1, hC1⟩, u1⟩ := ihf
    obtain ⟨m2, ⟨C2, hC2⟩, u2⟩ := ihf'
    refine ⟨m1.add m2, ⟨C1 + C2, fun g => (norm_add_le _ _).trans (add_le_add (hC1 g) (hC2 g))⟩, ?_⟩
    have e : (fun (t : ℕ) a => W.meanTr i (f + f') t a) = fun t a => W.meanTr i f t a + W.meanTr i f' t a := by
      funext t a
      unfold TowerWithFamilies.meanTr
      rw [← integral_add (integrable_mul_truncated_eulerProduct W hAx i f m1 C1 hC1 t a) (integrable_mul_truncated_eulerProduct W hAx i f' m2 C2 hC2 t a)]
      congr 1; funext g; simp [add_mul]
    rw [e]; exact ucs_add u1 u2
  | smul c f _ ihf =>
    obtain ⟨m1, ⟨C1, hC1⟩, u1⟩ := ihf
    refine ⟨m1.const_smul c, ⟨‖c‖ * C1, fun g => ?_⟩, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hC1 g) (norm_nonneg _)
    · have e : (fun (t : ℕ) a => W.meanTr i (c • f) t a) = fun t a => c * W.meanTr i f t a := by
        funext t a
        unfold TowerWithFamilies.meanTr
        rw [← integral_const_mul]
        congr 1; funext g; simp [mul_assoc]
      rw [e]; exact ucs_smul c u1

end ArtinGaloisProofs.FactorizationOverPlaces

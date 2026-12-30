import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.MonomialFactors
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

theorem ucs_add {α : Type*} {F G : ℕ → α → ℂ} {s : Set α} (hF : UniformCauchySeqOn F atTop s)
    (hG : UniformCauchySeqOn G atTop s) : UniformCauchySeqOn (fun t a => F t a + G t a) atTop s := by
  rw [Metric.uniformCauchySeqOn_iff] at *
  intro δ hδ
  obtain ⟨T1, h1⟩ := hF (δ / 2) (by linarith)
  obtain ⟨T2, h2⟩ := hG (δ / 2) (by linarith)
  refine ⟨max T1 T2, fun m hm n hn a ha => ?_⟩
  have e1 := h1 m (le_of_max_le_left hm) n (le_of_max_le_left hn) a ha
  have e2 := h2 m (le_of_max_le_right hm) n (le_of_max_le_right hn) a ha
  rw [dist_eq_norm] at *
  calc ‖F m a + G m a - (F n a + G n a)‖ = ‖(F m a - F n a) + (G m a - G n a)‖ := by ring_nf
    _ ≤ ‖F m a - F n a‖ + ‖G m a - G n a‖ := norm_add_le _ _
    _ < δ := by linarith

theorem ucs_smul {α : Type*} {F : ℕ → α → ℂ} {s : Set α} (c : ℂ) (hF : UniformCauchySeqOn F atTop s) :
    UniformCauchySeqOn (fun t a => c * F t a) atTop s := by
  rw [Metric.uniformCauchySeqOn_iff] at *
  intro δ hδ
  obtain ⟨T, h⟩ := hF (δ / (‖c‖ + 1)) (by positivity)
  refine ⟨T, fun m hm n hn a ha => ?_⟩
  have e := h m hm n hn a ha
  rw [dist_eq_norm] at *
  rw [← mul_sub, norm_mul]
  calc ‖c‖ * ‖F m a - F n a‖ ≤ (‖c‖ + 1) * ‖F m a - F n a‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (‖c‖ + 1) * (δ / (‖c‖ + 1)) := mul_lt_mul_of_pos_left e (by positivity)
    _ = δ := by field_simp

variable {B : Base} (W : TowerWithFamilies B)

theorem exists_norm_Vf_le (i : W.Fam) (b : B.P → ℂ) (hb : (Function.support b).Finite) :
    ∃ C, ∀ g, ‖W.NormalizedExponentialFunction i b g‖ ≤ C := by
  refine ⟨Real.exp (∑ p ∈ hb.toFinset, ‖b p‖ * ((W.N : ℝ) + 1) + ‖pr b b / 2‖), fun g => ?_⟩
  unfold TowerWithFamilies.NormalizedExponentialFunction
  rw [tsum_eq_sum (s := hb.toFinset) fun p hp => by
    simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hp; simp [hp]]
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (ArtinGaloisProofs.A6Poly.x_norm W i p g) (norm_nonneg _)

theorem w_cauchy [∀ v, IsProbabilityMeasure (W.hμ v)] (i : W.Fam) (s : Set (B.P → ℂ)) (v : B.V)
    (φ : grp W.n (B.split v) → ℂ) (hφ : Measurable φ) (Cφ : ℝ) (hCφ : ∀ h, ‖φ h‖ ≤ Cφ)
    (hmeas : ∀ (t : ℕ) a, Measurable (LocalGroupFactor W i v (part 0 t a)))
    (A : ℝ) (hA : ∀ (t : ℕ), ∀ a ∈ s, ∀ h, ‖LocalGroupFactor W i v (part 0 t a) h‖ ≤ A)
    (hcau : ∀ δ > 0, ∃ T : ℕ, ∀ t ≥ T, ∀ t' ≥ T, ∀ a ∈ s, ∀ h,
      ‖LocalGroupFactor W i v (part 0 t a) h - LocalGroupFactor W i v (part 0 t' a) h‖ ≤ δ) :
    UniformCauchySeqOn (fun (t : ℕ) a => ∫ h, φ h * LocalGroupFactor W i v (part 0 t a) h ∂W.hμ v) atTop s := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro δ hδ
  have hC0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 1)
  obtain ⟨T, hT⟩ := hcau (δ / (2 * (Cφ + 1))) (by positivity)
  refine ⟨T, fun m hm n hn a ha => ?_⟩
  have hI : ∀ t : ℕ, Integrable (fun h => φ h * LocalGroupFactor W i v (part 0 t a) h) (W.hμ v) := fun t =>
    Integrable.of_bound (hφ.mul (hmeas t a)).aestronglyMeasurable (Cφ * A) (Eventually.of_forall fun h => by
      rw [norm_mul]; exact mul_le_mul (hCφ h) (hA t a ha h) (norm_nonneg _) hC0)
  rw [dist_eq_norm, ← integral_sub (hI m) (hI n)]
  have hb : ∀ h, ‖φ h * LocalGroupFactor W i v (part 0 m a) h - φ h * LocalGroupFactor W i v (part 0 n a) h‖ ≤
      Cφ * (δ / (2 * (Cφ + 1))) := fun h => by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (hCφ h) (hT m hm n hn a ha h) (norm_nonneg _) hC0
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hb)).trans_lt ?_
  rw [probReal_univ, mul_one]
  calc Cφ * (δ / (2 * (Cφ + 1))) ≤ (Cφ + 1) * (δ / (2 * (Cφ + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = δ / 2 := by field_simp
    _ < δ := by linarith

end ArtinGaloisProofs.FactorizationOverPlaces

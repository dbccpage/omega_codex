import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.TruncationLength
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LegCutIntegral
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.FormalExponentialFacts

variable {B : Base}

theorem tame_part {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {nB : ℕ} {a : B.P → ℂ} (h : Tame W c i nB a) (lo hi : ℝ) :
    Tame W c i nB (part lo hi a) := by
  obtain ⟨m, s, d, u, J, hm, hk, rfl⟩ := h
  refine ⟨m, s, d, u, fun k => J k ∩ Set.Ioc lo hi, hm,
    fun k => ⟨(hk k).1, (hk k).2.1, (hk k).2.2.1.inter Set.ordConnected_Ioc, (hk k).2.2.2⟩, ?_⟩
  funext p
  simp only [part]
  by_cases h : lo < (nm p : ℝ) ∧ (nm p : ℝ) ≤ hi
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hJ : (nm p : ℝ) ∈ J k <;> simp [hJ, h]
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    have : ¬ ((nm p : ℝ) ∈ J k ∩ Set.Ioc lo hi) := fun h' => h h'.2
    simp only [this, if_false]

theorem tame_S (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {nB : ℕ} {a : B.P → ℂ}
    (h : Tame W c i nB a) : ∀ p, pl p ∈ W.S → a p = 0 := by
  obtain ⟨m, s, d, u, J, -, hk, rfl⟩ := h
  intro p hp
  show ∑ k, (if (nm p : ℝ) ∈ J k then s k * sh (d k) (u k) p else 0) = 0
  refine Finset.sum_eq_zero fun k _ => ?_
  have hd : d k p = 0 := by
    rcases (hk k).2.2.2 with h | h | ⟨π, -, h⟩ <;> rw [h]
    · simp [TowerWithFamilies.φ, off, hp]
    · simp [st, TowerWithFamilies.φ, off, ((hM B.toPlaces hP).1 p).2.2.1, hp]
    · simp [TowerWithFamilies.dat, off, hp]
  simp [sh, hd]

theorem dat_bd {a : B.P → ℂ} {Ka σ : ℝ} (hKa : ∀ p, ‖a p‖ ≤ Ka) (hnm : ∀ p : B.P, 0 < nm p) (lo hi : ℝ) (u : ℂ)
    (hu : u.re = σ) (p : B.P) : ‖sh (part lo hi a) u p‖ ≤ Ka * (nm p : ℝ) ^ (-σ) := by
  have h0 : 0 ≤ Ka := (norm_nonneg _).trans (hKa p)
  simp only [sh, part]
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (hnm p), neg_re, hu]
  split_ifs
  · exact mul_le_mul_of_nonneg_right (hKa p) (by positivity)
  · simp only [norm_zero, zero_mul]; positivity

theorem sum_bd {b : B.P → ℂ} {Ka σ : ℝ} (hZ : Summable fun p : B.P => (nm p : ℝ) ^ (-σ))
    (hb : ∀ p, ‖b p‖ ≤ Ka * (nm p : ℝ) ^ (-σ)) :
    Summable (fun p => ‖b p‖) ∧ ∑' p, ‖b p‖ ≤ Ka * ∑' p : B.P, (nm p : ℝ) ^ (-σ) := by
  have hs := (hZ.mul_left Ka).of_nonneg_of_le (fun p => norm_nonneg _) hb
  exact ⟨hs, (hs.tsum_le_tsum hb (hZ.mul_left Ka)).trans_eq tsum_mul_left⟩

theorem tsum_bd {b f : B.P → ℂ} {C : ℝ} (hb : Summable fun p => ‖b p‖) (hf : ∀ p, ‖f p‖ ≤ C) :
    ‖∑' p, b p * f p‖ ≤ (∑' p, ‖b p‖) * C := by
  have h1 : ∀ p, ‖b p * f p‖ ≤ ‖b p‖ * C := fun p => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf p) (norm_nonneg _)
  have h2 : Summable fun p => ‖b p * f p‖ := (hb.mul_right C).of_nonneg_of_le (fun _ => norm_nonneg _) h1
  calc ‖∑' p, b p * f p‖ ≤ ∑' p, ‖b p * f p‖ := norm_tsum_le_tsum_norm h2
    _ ≤ ∑' p, ‖b p‖ * C := h2.tsum_le_tsum h1 (hb.mul_right C)
    _ = (∑' p, ‖b p‖) * C := tsum_mul_right

theorem norm_Vf_le_exp (W : TowerWithFamilies B) (i : W.Fam) {b : B.P → ℂ} {S D : ℝ} (g : W.K)
    (h1 : ‖∑' p, b p * W.x i p g‖ ≤ S) (h2 : ‖pr b b‖ ≤ D) : ‖W.NormalizedExponentialFunction i b g‖ ≤ Real.exp (S + D / 2) := by
  unfold TowerWithFamilies.NormalizedExponentialFunction
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ((re_le_norm _).trans ((norm_sub_le _ _).trans ?_))
  rw [norm_div, Complex.norm_two]
  linarith

theorem nrmK_two_le_of_bound (W : TowerWithFamilies B) [IsProbabilityMeasure W.μK] {h : W.K → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hh : ∀ g, ‖h g‖ ≤ M) : W.integralLpNorm 2 h ≤ M := by
  unfold TowerWithFamilies.integralLpNorm
  have h1 : ∫ g, ‖h g‖ ^ (2 : ℝ) ∂W.μK ≤ M ^ (2 : ℝ) := by
    have := norm_integral_le_of_norm_le_const (μ := W.μK) (f := fun g => ‖h g‖ ^ (2 : ℝ)) (C := M ^ (2 : ℝ))
      (ae_of_all _ fun g => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hh g) (by norm_num))
    simp only [probReal_univ, mul_one] at this
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
  calc (∫ g, ‖h g‖ ^ (2 : ℝ) ∂W.μK) ^ (1 / 2 : ℝ) ≤ (M ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h1 (by norm_num)
    _ = M := by rw [← Real.rpow_mul hM0]; norm_num

end ArtinGaloisProofs.LegCutIntegral

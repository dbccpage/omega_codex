import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.TruncationBound
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis

theorem tr_bound {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (z : ℂ)
    (hz : ‖z‖ = 1) (d : ℕ) : ‖((z • U) ^ d).trace‖ ≤ N := by
  rw [smul_pow, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_pow, hz, one_pow, one_mul]
  have hUd : U ^ d ∈ Matrix.unitaryGroup (Fin N) ℂ := pow_mem hU d
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖Matrix.diag (U ^ d) i‖ ≤ ∑ i : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hUd i i
    _ = N := by simp

theorem x_bound {Bs : Base} (W : TowerWithFamilies Bs) (i : W.Fam) (p : Bs.P) (g : W.K) :
    ‖W.x i p g‖ ≤ W.N + 1 := by
  have hd : (1 : ℝ) ≤ Real.sqrt (deg p) := by
    rw [Real.one_le_sqrt]; exact_mod_cast (p.1.2.2.pos : 1 ≤ deg p)
  have hU : (g (pl p)).val.val ∈ Matrix.unitaryGroup (Fin (2 * W.n + 1)) ℂ := (g (pl p)).val.prop
  have hζ : ‖(W.ζ i (pl p) : ℂ)‖ = 1 := Circle.norm_coe _
  have htr : ‖W.tracePowerAtPrime i p g‖ ≤ W.N := by
    have h1 := tr_bound _ hU _ hζ (deg p)
    have h2 := tr_bound _ hU 1 (by simp) (deg p)
    rw [one_smul] at h2
    unfold TowerWithFamilies.tracePowerAtPrime
    have eN : ((2 * W.n + 1 : ℕ) : ℝ) = W.N := by simp [TowerWithFamilies.N]
    rw [eN] at h1 h2
    split_ifs
    · rwa [Complex.norm_conj]
    · exact h1
    · exact h2
  have hmu : ‖mu p‖ ≤ 1 := by unfold mu; split_ifs <;> simp
  unfold TowerWithFamilies.x
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  calc ‖W.tracePowerAtPrime i p g - mu p‖ ≤ ‖W.tracePowerAtPrime i p g‖ + ‖mu p‖ := norm_sub_le _ _
    _ ≤ W.N + 1 := add_le_add htr hmu
    _ ≤ (W.N + 1) * Real.sqrt (deg p) := by
        have : (0 : ℝ) ≤ W.N + 1 := by positivity
        nlinarith

theorem isFiniteMeasure_and_measureReal_univ_le_one {Bs : Base} (W : TowerWithFamilies Bs) : IsFiniteMeasure W.μK ∧ W.μK.real Set.univ ≤ 1 := by
  unfold TowerWithFamilies.μK
  by_cases h : ∀ v, IsProbabilityMeasure (W.hμ v)
  · haveI := h
    exact ⟨inferInstance, by simp⟩
  · have e : Measure.infinitePi W.hμ = 0 := by unfold Measure.infinitePi; rw [dif_neg h]
    rw [e]
    exact ⟨inferInstance, by simp⟩

theorem nrm_le {Bs : Base} (W : TowerWithFamilies Bs) (f : W.K → ℂ) (D : ℝ) (hD : 0 ≤ D) (hf : ∀ g, ‖f g‖ ≤ D) :
    W.integralLpNorm 2 f ≤ D := by
  obtain ⟨hfin, hle⟩ := isFiniteMeasure_and_measureReal_univ_le_one W
  unfold TowerWithFamilies.integralLpNorm
  have h1 : ∫ g, ‖f g‖ ^ (2 : ℝ) ∂W.μK ≤ D ^ (2 : ℝ) := by
    have := norm_integral_le_of_norm_le_const (μ := W.μK) (f := fun g => ‖f g‖ ^ (2 : ℝ)) (C := D ^ (2 : ℝ))
      (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hf g) (by norm_num))
    calc _ ≤ ‖∫ g, ‖f g‖ ^ (2 : ℝ) ∂W.μK‖ := Real.le_norm_self _
      _ ≤ D ^ (2 : ℝ) * W.μK.real Set.univ := this
      _ ≤ D ^ (2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = D ^ (2 : ℝ) := mul_one _
  have h0 : 0 ≤ ∫ g, ‖f g‖ ^ (2 : ℝ) ∂W.μK := integral_nonneg fun g => by positivity
  calc (∫ g, ‖f g‖ ^ (2 : ℝ) ∂W.μK) ^ (1 / (2 : ℝ)) ≤ (D ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow h0 h1 (by norm_num)
    _ = D := by rw [← Real.rpow_mul hD]; norm_num

end ArtinGaloisProofs.a12_s12

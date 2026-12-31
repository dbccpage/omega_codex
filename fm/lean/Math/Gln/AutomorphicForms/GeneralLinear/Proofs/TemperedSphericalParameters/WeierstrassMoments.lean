import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedSphericalParameters.CutoffCapelli

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedSphericalParameters_loc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

open scoped ComplexOrder in
theorem unitary_of_norm_le_of_one_le_det (x : Matrix (Fin n) (Fin n) 𝕜) (h1 : NN (x : Mx n 𝕜) ≤ n) (h2 : 1 ≤ ‖x.det‖ ^ 2) : x * x.conjTranspose = 1 ∧ ‖x.det‖ ^ 2 = 1 := by
  have hP : (x * x.conjTranspose).PosSemidef := posSemidef_self_mul_conjTranspose x
  have hA := hP.isHermitian
  have e1 : ∑ i, hA.eigenvalues i = NN (x : Mx n 𝕜) := by
    have := hA.trace_eq_sum_eigenvalues
    apply RCLike.ofReal_injective (K := 𝕜)
    rw [RCLike.ofReal_sum, ← this]
    simp [NN, Matrix.trace, Matrix.mul_apply, RCLike.mul_conj]
  have e2 : ∏ i, hA.eigenvalues i = ‖x.det‖ ^ 2 := by
    have := hA.det_eq_prod_eigenvalues
    apply RCLike.ofReal_injective (K := 𝕜)
    rw [RCLike.ofReal_prod, ← this, det_mul, det_conjTranspose]
    simp [RCLike.mul_conj]
  have p : ∀ i, 0 < hA.eigenvalues i := fun i => (hP.eigenvalues_nonneg i).lt_of_ne fun h => by
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h.symm] at e2
    linarith
  have e3 : ∀ i, hA.eigenvalues i = 1 := by
    by_contra hn
    obtain ⟨i, hi⟩ := not_forall.1 hn
    have := Finset.sum_lt_sum (s := Finset.univ) (f := fun i => Real.log (hA.eigenvalues i)) (g := fun i => hA.eigenvalues i - 1)
      (fun i _ => Real.log_le_sub_one_of_pos (p i)) ⟨i, Finset.mem_univ _, Real.log_lt_sub_one_of_pos (p i) hi⟩
    rw [← Real.log_prod fun i _ => (p i).ne', e2, Finset.sum_sub_distrib, e1] at this
    have := Real.log_nonneg h2
    simp at *
    linarith
  refine ⟨?_, by rw [← e2]; simp [e3]⟩
  rw [hA.spectral_theorem, show (RCLike.ofReal ∘ hA.eigenvalues : Fin n → 𝕜) = fun _ => 1 from funext fun i => by simp [e3], diagonal_one, map_one]

theorem integral_comp_mul_eq_zero_of_moments_eq_zero {X : Type} [MeasurableSpace X] (m : Measure X) (u : X → ℝ) (G : X → ℂ) (C : ℝ) (hu : AEStronglyMeasurable u m) (hC : ∀ᵐ x ∂m, u x ∈ Icc 0 C) (hG : Integrable G m)
    (h : ∀ j : ℕ, ∫ x, (u x : ℂ) ^ j * G x ∂m = 0) (φ : ℝ → ℝ) (hφ : Continuous φ) : Integrable (fun x => (φ (u x) : ℂ) * G x) m ∧ ∫ x, (φ (u x) : ℂ) * G x ∂m = 0 := by
  have ig : ∀ ψ : ℝ → ℝ, Continuous ψ → Integrable (fun x => (ψ (u x) : ℂ) * G x) m := fun ψ hψ => by
    obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (hψ.continuousOn (s := Icc (0 : ℝ) C))
    exact hG.bdd_mul ((continuous_ofReal.comp hψ).comp_aestronglyMeasurable hu) (hC.mono fun x hx => by simpa using hA _ hx)
  refine ⟨ig φ hφ, norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)⟩
  have hp : 0 < ∫ x, ‖G x‖ ∂m + 1 := by positivity
  obtain ⟨p, hp'⟩ := exists_polynomial_near_of_continuousOn 0 C φ hφ.continuousOn (ε / (∫ x, ‖G x‖ ∂m + 1)) (by positivity)
  have z : ∫ x, ((p.eval (u x) : ℝ) : ℂ) * G x ∂m = 0 := by
    simp only [Polynomial.eval_eq_sum_range]
    push_cast
    simp only [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun i _ => Integrable.const_mul (by simpa using ig (· ^ i) (continuous_pow i)) _]
    simp only [integral_const_mul, h, mul_zero, Finset.sum_const_zero]
  rw [← norm_neg, ← zero_add (-_), ← z, ← sub_eq_add_neg, ← integral_sub (ig _ p.continuous) (ig φ hφ)]
  refine (norm_integral_le_of_norm_le (hG.norm.const_mul (ε / (∫ x, ‖G x‖ ∂m + 1))) (hC.mono fun x hx => ?_)).trans ?_
  · rw [← sub_mul, norm_mul, ← ofReal_sub, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hp' _ hx).le (norm_nonneg _)
  · rw [integral_const_mul, zero_add, div_mul_eq_mul_div, div_le_iff₀ hp]
    nlinarith

end GeneralLinearForms.Proofs₂.TemperedSphericalParameters_loc

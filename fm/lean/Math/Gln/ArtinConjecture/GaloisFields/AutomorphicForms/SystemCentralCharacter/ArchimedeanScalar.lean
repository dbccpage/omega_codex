import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.AdelicConjugation
import Gln.ArtinConjecture.GaloisFields.RealGroups.OrbitDecay.Hilbert90
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter

theorem sum_rho (N : ℕ) : ∑ j : Fin N, ((N : ℂ) - 1 - 2 * (j.val : ℂ)) = 0 := by
  have h := Fintype.sum_equiv (Fin.revPerm (n := N)) (fun j : Fin N => ((N : ℂ) - 1 - 2 * (j.val : ℂ)))
    (fun j => ((N : ℂ) - 1 - 2 * ((Fin.rev j).val : ℂ))) (fun j => by simp)
  have h2 : ∀ j : Fin N, ((N : ℂ) - 1 - 2 * (j.val : ℂ)) + ((N : ℂ) - 1 - 2 * ((Fin.rev j).val : ℂ)) = 0 := by
    intro j
    rw [Fin.val_rev]
    have hj : j.val + 1 ≤ N := j.isLt
    rw [Nat.cast_sub hj]
    push_cast
    ring
  have h3 : 2 * ∑ j : Fin N, ((N : ℂ) - 1 - 2 * (j.val : ℂ)) = 0 := by
    rw [two_mul]
    conv_lhs => arg 2; rw [h]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => h2 j
  simpa using h3

theorem weight_factor {N : ℕ} (m : Fin N → ℤ) (x : ℂ) :
    (∏ j : Fin N, (Complex.exp x / conj (Complex.exp x)) ^ m j *
      ((‖Complex.exp x‖ : ℂ) ^ ((N : ℂ) - 1 - 2 * (j.val : ℂ)))) =
      Complex.exp ((x - conj x) * ∑ j, (m j : ℂ)) := by
  have h1 : Complex.exp x / conj (Complex.exp x) = Complex.exp (x - conj x) := by
    rw [← Complex.exp_conj, Complex.exp_sub]
  have h2 : (‖Complex.exp x‖ : ℂ) = Complex.exp (x.re : ℂ) := by
    rw [Complex.norm_exp, Complex.ofReal_exp]
  have h3 : ∀ c : ℂ, Complex.exp (x.re : ℂ) ^ c = Complex.exp ((x.re : ℂ) * c) := by
    intro c
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by simp [Real.pi_pos])
      (by simp [Real.pi_pos.le])]
  simp only [h1, h2, h3, ← Complex.exp_int_mul, ← Complex.exp_add]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rho, mul_zero, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem det_orth_ne {N : ℕ} (o : Matrix.orthogonalGroup (Fin N) ℝ) :
    ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have h := Matrix.mem_unitaryGroup_iff.mp o.2
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at h2
  have : (o : Matrix (Fin N) (Fin N) ℝ).det ≠ 0 := left_ne_zero_of_mul_eq_one h2
  simpa using this

theorem arch_scalar {N : ℕ} (Φw v : Matrix (Fin N) (Fin N) ℂ → ℂ) (m : Fin N → ℤ) (hps : ArtinGalois.EllipticWhittakerLocal.IsInPrincipalSeries m v)
    (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ))
    (hint : ∀ a : Matrix (Fin N) (Fin N) ℂ, IsUnit a.det →
      Φw (a⁻¹ * a.map star) = ∫ o, v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * a) ∂μ)
    (S : Matrix (Fin N) (Fin N) ℂ) (hS : S * S.map conj = 1) (x : ℂ) :
    Φw (((Complex.exp x)⁻¹ * conj (Complex.exp x)) • S) =
      Complex.exp ((x - conj x) * ∑ j, (m j : ℂ)) * Φw S := by
  obtain ⟨a, ha, -, haS⟩ := ArtinGalois.EllipticWhittakerLocal.hilbertNinetyUnitDetClaim_holds N S hS
  have hζ : Complex.exp x ≠ 0 := Complex.exp_ne_zero x
  set ζ := Complex.exp x with hζdef
  have hb : IsUnit (ζ • a).det := by
    rw [Matrix.det_smul, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ hζ) (isUnit_iff_ne_zero.mp ha)
  have hbinv : (ζ • a)⁻¹ = ζ⁻¹ • a⁻¹ := Matrix.inv_eq_left_inv (by
    rw [smul_mul_smul, inv_mul_cancel₀ hζ, one_smul, Matrix.nonsing_inv_mul _ ha])
  have hbstar : (ζ • a).map star = conj ζ • a.map star := by
    ext i j; simp [Matrix.map_apply, Matrix.smul_apply]
  have key : (ζ • a)⁻¹ * (ζ • a).map star = (ζ⁻¹ * conj ζ) • S := by
    rw [hbinv, hbstar, smul_mul_smul, ← haS]
    rfl
  have hS' : S = a⁻¹ * a.map star := haS.symm
  rw [← key, hint _ hb]
  have hv : ∀ o : Matrix.orthogonalGroup (Fin N) ℝ,
      v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * (ζ • a)) =
        Complex.exp ((x - conj x) * ∑ j, (m j : ℂ)) * v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * a) := by
    intro o
    rw [Matrix.mul_smul, Matrix.smul_eq_diagonal_mul]
    have hO : IsUnit ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * a).det := by
      rw [Matrix.det_mul, isUnit_iff_ne_zero]
      exact mul_ne_zero (det_orth_ne o) (isUnit_iff_ne_zero.mp ha)
    rw [hps _ _ (Matrix.blockTriangular_diagonal _) (by
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero]; exact Finset.prod_ne_zero_iff.mpr fun _ _ => hζ) hO]
    congr 1
    rw [← weight_factor m x]
    simp only [Matrix.diagonal_apply_eq]
    rfl
  simp_rw [hv]
  rw [integral_const_mul, ← hint _ ha, ← hS']

end ArtinGaloisProofs.SystemCentralCharacter

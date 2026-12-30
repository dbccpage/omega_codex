import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open DworkFamily.St ArtinGalois.Aut ArtinGalois.Data NumberField

theorem ThetaMeasures.Desc.degZero_holds : ThetaMeasures.Desc.DegZero := by
  intro G _ deg k k' R R' hsurj h g
  by_cases hg : Multiplicative.toAdd (deg g) = 0
  swap
  · exact h g hg
  obtain ⟨Φ, hΦ⟩ := hsurj (Multiplicative.ofAdd 1)
  have hd : ∀ n : ℕ, (R g * (R Φ) ^ (n + 1)).trace = (R' g * (R' Φ) ^ (n + 1)).trace := by
    intro n
    have hdeg : Multiplicative.toAdd (deg (g * Φ ^ (n + 1))) ≠ 0 := by
      rw [map_mul, map_pow, hΦ, toAdd_mul, hg, toAdd_pow, toAdd_ofAdd]
      simp
      omega
    simpa only [map_mul, map_pow] using h _ hdeg
  have hq : ∀ q : Polynomial ℂ,
      (R g * Polynomial.aeval (R Φ) (Polynomial.X * q)).trace =
        (R' g * Polynomial.aeval (R' Φ) (Polynomial.X * q)).trace := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp only [mul_add, map_add, Matrix.trace_add, ha, hb]
    | monomial n c =>
      rw [Polynomial.X_mul_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        ← Algebra.smul_def, ← Algebra.smul_def, mul_smul_comm, mul_smul_comm,
        Matrix.trace_smul, Matrix.trace_smul, hd]
  set p := (R Φ).charpoly * (R' Φ).charpoly
  have hz : Polynomial.aeval (R Φ) p = 0 := by
    simp [p, Matrix.aeval_self_charpoly]
  have hz' : Polynomial.aeval (R' Φ) p = 0 := by
    simp [p, Matrix.aeval_self_charpoly]
  have hne : ∀ {m : ℕ} (T : G →* Matrix (Fin m) (Fin m) ℂ), (T Φ).charpoly.coeff 0 ≠ 0 := by
    intro m T hc
    have hu := (Matrix.isUnit_iff_isUnit_det _).1 ((Group.isUnit Φ).map T)
    rw [Matrix.det_eq_sign_charpoly_coeff, hc, mul_zero] at hu
    exact not_isUnit_zero hu
  have hp : p.coeff 0 ≠ 0 := by
    simp only [p, Polynomial.mul_coeff_zero]
    exact mul_ne_zero (hne R) (hne R')
  rw [← Polynomial.X_mul_divX_add p] at hz hz'
  have h1 := congrArg (fun M => (R g * M).trace) hz
  have h2 := congrArg (fun M => (R' g * M).trace) hz'
  simp only [map_add, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, mul_add, mul_zero,
    mul_smul_comm, mul_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul] at h1 h2
  have h3 : p.coeff 0 * (R g).trace = p.coeff 0 * (R' g).trace := by
    linear_combination h1 - h2 - hq p.divX
  exact mul_left_cancel₀ hp h3

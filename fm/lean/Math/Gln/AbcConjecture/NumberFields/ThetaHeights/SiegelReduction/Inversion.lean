module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.InversionMap
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.InversionThetaConstants
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private theorem isSymm_partialInversion {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ.IsSymm) :
    (partialInversion τ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · rfl
  · simp [partialInversion, hj, hτ.apply 0 j]
  · simp [partialInversion, hi, hτ.apply 0 i]
  · simp only [partialInversion, of_apply, hi, hj, ite_false]
    rw [hτ.apply i j, hτ.apply 0 i, hτ.apply 0 j]
    ring

private theorem entry_zero_ne_zero {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos := hτ.2.diag_pos (i := 0)
  simp [h] at hpos

private theorem siegel_partialInversion {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ) :
    Siegel (partialInversion τ) := by
  rw [← mobius_inversionMatrix (entry_zero_ne_zero hτ)]
  exact siegel_mobius inversionMatrix_mem hτ

private theorem inversionFactor_ne_zero {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ) :
    inversionFactor τ ≠ 0 := by
  rw [inversionFactor, Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (entry_zero_ne_zero hτ))

private theorem partialInversion_partialInversion {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    partialInversion (partialInversion τ) = of fun i j =>
      if i = 0 then (if j = 0 then τ 0 0 else -τ 0 j) else if j = 0 then -τ i 0 else τ i j := by
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp [partialInversion]
  · simp [partialInversion, hj]
    field_simp
  · simp [partialInversion, hi]
    field_simp
  · simp [partialInversion, hi, hj]
    field_simp
    ring

private theorem partialInversion_four {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    partialInversion (partialInversion (partialInversion (partialInversion τ))) = τ := by
  rw [partialInversion_partialInversion h, partialInversion_partialInversion (by simpa using h)]
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj]
  · simp [hi]
  · simp [hi, hj]

private theorem levelRoot_pow_six_mul_sq {M : ℕ} (hM : M ≠ 0) : levelRoot M ^ (6 * M ^ 2) = -I := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have h : ((6 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = Real.pi * I + Real.pi / 2 * I := by
    push_cast
    field_simp
    ring
  rw [levelRoot, ← Complex.exp_nat_mul, h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

private theorem inversionFactor_sq (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    inversionFactor τ ^ 2 = (-I * τ 0 0)⁻¹ := by
  have h : ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = -1 := by norm_num
  rw [inversionFactor, ← Complex.cpow_nat_mul, h, Complex.cpow_neg_one]

private theorem inv_entry_zero_eq (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (τ 0 0)⁻¹ = -I * inversionFactor τ ^ 2 := by
  rw [inversionFactor_sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr I_ne_zero), one_mul]

private theorem det_inversionVector (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (Matrix.of fun j k => inversionVector τ (Pi.single j 1) k).det = (τ 0 0)⁻¹ := by
  rw [det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [inversionVector, Fin.succ_ne_zero]
  · intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      simp at hij
    have hji : j ≠ i := ne_of_lt hij
    simp [inversionVector, Pi.single_apply, hji, Ne.symm hi]

theorem exists_thetaSymmetry_partialInversion {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : ThetaSymmetry (g + 1) M, ∀ τ, Γ.act τ = partialInversion τ := by
  have : NeZero M := ⟨hM.ne'⟩
  have h2 : 2 ∣ M := (Nat.dvd_of_mod_eq_zero (by norm_num : 4 % 2 = 0)).trans h4
  obtain ⟨e, he⟩ := exists_levelMoment_partialInversion (g := g) (M := M)
  have hsymm : ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, τ.IsSymm → (partialInversion τ).IsSymm :=
    fun τ hτ => isSymm_partialInversion hτ
  refine ⟨{
    map := coneMap partialInversion inversionFactor
    contDiffOn := contDiffOn_coneMap_partialInversion
    mapsTo := fun x hx => by
      show Siegel (baseMatrix (coneMap partialInversion inversionFactor x))
      rw [baseMatrix_coneMap hsymm]
      exact siegel_partialInversion hx
    surjOn := fun y hy => by
      have hy' : Siegel (baseMatrix y) := hy
      have hσ : Siegel (partialInversion (partialInversion (partialInversion (baseMatrix y)))) :=
        siegel_partialInversion (siegel_partialInversion (siegel_partialInversion hy'))
      obtain ⟨x, hxσ, hxn⟩ := exists_baseOpen hσ
        (y none / inversionFactor (partialInversion (partialInversion (partialInversion (baseMatrix y)))))
      refine ⟨x.1, x.2, funext fun o => ?_⟩
      cases o with
      | none =>
        rw [coneMap_none, hxσ, hxn, div_mul_cancel₀ _ (inversionFactor_ne_zero hσ)]
      | some p =>
        have hm : baseMatrix (coneMap partialInversion inversionFactor x.1) = baseMatrix y := by
          rw [baseMatrix_coneMap hsymm, hxσ, partialInversion_four (entry_zero_ne_zero hy')]
        exact congrFun (siegelMatrix_injective hm) p
    act := partialInversion
    factor := inversionFactor
    baseMatrix_map := fun x => baseMatrix_coneMap hsymm _ x.1
    map_none := fun x => coneMap_none _ _ x.1
    factor_ne_zero := fun _ hτ => inversionFactor_ne_zero hτ
    perm := inversionPerm M
    classPerm := inversionPerm 2
    exponent := e
    volumeExponent := 6 * M ^ 2 * (g + 2)
    gradientExponent := 6 * M ^ 2
    inQuarterClass := fun _ _ h => inQuarterClass_inversionPerm h4 h
    sameParity := fun _ _ h => sameParity_inversionPerm h2 h
    thetaConstant_eq := fun τ hτ a => by
      rw [thetaConstant, thetaConstant, thetaFunction_eq_levelMoment, thetaFunction_eq_levelMoment]
      exact (he τ hτ a).1
    gradientDeterminant_eq := fun τ hτ E => ?_
    det_fderiv := fun x => by
      rw [det_fderiv_coneMap_partialInversion, pow_mul, levelRoot_pow_six_mul_sq hM.ne'] }, fun _ => rfl⟩
  set G : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
    Matrix.of fun i k => levelMoment {k} M (partialInversion τ) 0 (inversionPerm M (E i))
  set L : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun j k => inversionVector τ (Pi.single j 1) k
  have hrows : (Matrix.of fun i j => levelMoment {j} M τ 0 (E i)) =
      Matrix.of fun i j => (levelRoot M ^ e (E i) * inversionFactor τ) * (G * Lᵀ) i j := by
    ext i j
    rw [of_apply, (he τ hτ (E i)).2 j, of_apply, Matrix.mul_apply]
    simp only [G, L, of_apply, transpose_apply, mul_comm]
  have hprod : ∏ i, (levelRoot M ^ e (E i) * inversionFactor τ) =
      levelRoot M ^ (∑ i, e (E i)) * inversionFactor τ ^ (g + 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hG : G.det = gradientDeterminant M (partialInversion τ) (inversionPerm M ∘ E) := rfl
  rw [gradientDeterminant, hrows, det_mul_column, hprod, det_mul, det_transpose, ← hG,
    det_inversionVector, inv_entry_zero_eq, ← levelRoot_pow_six_mul_sq hM.ne']
  ring

end AbcNumberFields.ThetaHeights

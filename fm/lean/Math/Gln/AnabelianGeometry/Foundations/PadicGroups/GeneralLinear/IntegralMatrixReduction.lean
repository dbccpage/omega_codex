import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Spherical.PieriCosets
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k : ℕ}

abbrev chainA_b (h : GL (Fin k) O) : Matrix (Fin k) (Fin k) (κ O) := h.val.map (IsLocalRing.residue O)
abbrev chainA_m (h : GL (Fin k) O) : GL (Fin k) K := GeneralLinearGroup.map O.subtype h
theorem integralMatrixReduction_mul (h h' : GL (Fin k) O) : chainA_b (h * h') = chainA_b h * chainA_b h' := Matrix.map_mul
theorem chainA_b1 : chainA_b (1 : GL (Fin k) O) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem uniformizerDiagonal_mul_mul_apply (u : GL (Fin k) K) (s t : Fin k → ℤ) (a b) : (pw π s * u * pw π t).val a b = π ^ (s a + t b) * u.val a b := by
  rw [Units.val_mul, Units.val_mul, diagonalZpow_val, diagonalZpow_val, mul_diagonal, diagonal_mul, zpow_add₀ π.ne_zero]
  ring
variable {W J : GL (Fin (k + 1)) K → (Fin (k + 1) → κ O) → Om}
private theorem stab (F : Fr O π ψ) (Y : IsLowerResidueFunction O W) (l : Fin (k + 1)) (h : GL (Fin (k + 1)) O)
    (e : Pi.single l 1 ᵥ* chainA_b h = Pi.single l 1) (g) :
    W (g * chainA_m h * pw π (Pi.single l 1)) (Pi.single l 1) = W (g * pw π (Pi.single l 1)) (Pi.single l 1) := by
  have e' : ∀ b, IsLocalRing.residue O (h.val l b) = (Pi.single l 1 : _ → κ O) b := fun b => by simpa using congrFun e b
  obtain ⟨u, hu⟩ : (pw π (Pi.single l 1))⁻¹ * chainA_m h * pw π (Pi.single l 1) ∈ IntegralGeneralLinearSubgroup O (k + 1) :=
    mem_Kg_of_int_of_valuation_det ((integral_uniformizerDiagonal_inv_mul_mul_iff _ _ _).2 fun a b => by
      by_cases q : a = l ∧ b ≠ l
      · have := (pieriA_res F _ 0).1 ((e' b).trans (by simp [q.2]))
        simpa [q.1, q.2] using this
      · refine isDivisibleByUniformizerPow_mono F (isDivisibleByUniformizerPow_zero_iff_mem.2 (h.val a b).2) ?_
        simp only [Pi.single_apply]
        split_ifs <;> omega)
      (by rw [Units.val_mul, Units.val_mul, det_units_conj', valuation_det_eq_one_of_mem_maximalCompact ⟨h, rfl⟩])
  have := Y.2 (g * pw π (Pi.single l 1)) u (Pi.single l 1)
  rw [hu] at this
  convert this using 2
  · group
  · funext a
    have c : (u.val a l : K) = _ := congrArg (fun x : GL (Fin (k + 1)) K => x.val a l) hu
    simp only [diagonalZpow_inv, uniformizerDiagonal_mul_mul_apply] at c
    rw [mulVec_single_one, col_apply, map_apply]
    by_cases q : a = l
    · subst q
      rw [← e']
      congr 1
      exact Subtype.ext (by simpa using c.symm)
    · rw [Pi.single_eq_of_ne q, eq_comm, ← map_zero (IsLocalRing.residue O), pieriA_res F, c]
      simp [q, IsDivisibleByUniformizerPow]
theorem chainA_row (l : Fin k) {y : Fin k → κ O} (h : y ≠ 0) : ∃ h : GL (Fin k) O, Pi.single l 1 ᵥ* chainA_b h = y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det ((updateRow 1 j fun b => pieriA_l (y b)).submatrix (Equiv.swap j l) id)).2 (by
    rw [det_permute, ← cramer_transpose_apply, transpose_one, cramer_one]
    refine IsUnit.mul ((Equiv.Perm.sign _).isUnit.map (Int.castRingHom O)) ?_
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by simpa [pieriA_lr] using hj))
  exact ⟨u, funext fun b => by simp [hu, pieriA_lr]⟩
theorem residueFunctionTransform_single_last_vecMul (I : IsResidueFunctionTransform O π W J) (h : GL (Fin (k + 1)) O) (g) : J g (Pi.single (Fin.last k) 1 ᵥ* chainA_b h) =
    W (g * chainA_m h⁻¹ * pw π (Pi.single (Fin.last k) 1)) (Pi.single (Fin.last k) 1) := by
  rw [← I.2.2, ← I.2.1.2 (g * chainA_m h⁻¹) h, chainA_m, map_inv, inv_mul_cancel_right]
theorem chainA_ex (F : Fr O π ψ) (Y : IsLowerResidueFunction O W) : ∃! J, IsResidueFunctionTransform O π W J := by
  refine existsUnique_of_exists_of_unique ?_ fun J J' a b => funext₂ fun g y => ?_
  swap
  · by_cases h : y = 0
    · rw [h, a.2.1.1, b.2.1.1]
    · obtain ⟨u, rfl⟩ := chainA_row (Fin.last k) h
      rw [residueFunctionTransform_single_last_vecMul a, residueFunctionTransform_single_last_vecMul b]
  choose! c hc using fun y : Fin (k + 1) → κ O => chainA_row (Fin.last k) (y := y)
  let J := fun g y => if y = 0 then 0 else W (g * chainA_m (c y)⁻¹ * pw π (Pi.single (Fin.last k) 1)) (Pi.single (Fin.last k) 1)
  have key : ∀ (h : GL (Fin (k + 1)) O) g, J g (Pi.single (Fin.last k) 1 ᵥ* chainA_b h) =
      W (g * chainA_m h⁻¹ * pw π (Pi.single (Fin.last k) 1)) (Pi.single (Fin.last k) 1) := fun h g => by
    have e : (Pi.single (Fin.last k) 1 ᵥ* chainA_b h) ᵥ* chainA_b h⁻¹ = Pi.single (Fin.last k) 1 := by
      rw [vecMul_vecMul, ← integralMatrixReduction_mul, mul_inv_cancel, chainA_b1, vecMul_one]
    generalize Pi.single (Fin.last k) 1 ᵥ* chainA_b h = y at e
    have n : y ≠ 0 := by rintro rfl; simpa using congrFun e (Fin.last k)
    simp only [J, if_neg n]
    rw [← stab F Y _ (c y * h⁻¹) (by rw [integralMatrixReduction_mul, ← vecMul_vecMul, hc y n, e])]
    simp only [chainA_m, map_mul, map_inv, ← mul_assoc, inv_mul_cancel_right]
  refine ⟨J, Y, ⟨fun g => if_pos rfl, fun g h y => ?_⟩, fun g => ?_⟩
  · by_cases n : y = 0
    · simp [n, J]
    · obtain ⟨u, rfl⟩ := chainA_row (Fin.last k) n
      rw [vecMul_vecMul, ← integralMatrixReduction_mul, key, key]
      simp only [chainA_m, map_mul, map_inv, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  · simpa only [chainA_b1, vecMul_one, inv_one, chainA_m, map_one, mul_one] using key 1 g
theorem isLeftWhittakerEquivariant_residueFunctionTransform (I : IsResidueFunctionTransform O π W J) (L : ∀ x, IsLeftWhittakerEquivariant ψ fun g => W g x) (y) : IsLeftWhittakerEquivariant ψ fun g => J g y := fun n g u => by
  by_cases h : y = 0
  · simp [h, I.2.1.1]
  · obtain ⟨u, rfl⟩ := chainA_row (Fin.last k) h
    simp only [residueFunctionTransform_single_last_vecMul I, mul_assoc]
    exact L _ _ _ ‹_›
theorem chainA_e (I : IsResidueFunctionTransform O π W J) (g) (i) : J g (Pi.single i 1) = W (g * pw π (Pi.single i 1)) (Pi.single i 1) := by
  let σ := Equiv.swap i (Fin.last k)
  obtain ⟨h, hh⟩ := submatrixPermGL_one_mem_Kg (O := O) σ 1
  have e : ∀ a b, IsLocalRing.residue O (h.val a b) = if σ a = b then 1 else 0 := fun a b => by
    have c : (h.val a b : K) = if σ a = b then 1 else 0 := congrArg (fun x : GL (Fin (k + 1)) K => x.val a b) hh
    split_ifs at c ⊢
    · rw [show h.val a b = 1 from Subtype.ext c, map_one]
    · rw [show h.val a b = 0 from Subtype.ext c, map_zero]
  have := residueFunctionTransform_single_last_vecMul I h g
  rw [show Pi.single (Fin.last k) 1 ᵥ* chainA_b h = Pi.single i 1 by ext b; simp [e, σ, Pi.single_apply, eq_comm]] at this
  rw [this, show (Pi.single (Fin.last k) 1 : _ → κ O) = chainA_b h *ᵥ Pi.single i 1 by
    ext b; simp [e, σ, Pi.single_apply, Equiv.swap_apply_eq_iff], ← I.1.2, chainA_m, map_inv, hh]
  congr 1
  rw [mul_assoc, mul_assoc, mul_right_inj, inv_mul_eq_iff_eq_mul]
  refine Units.ext (Matrix.ext fun a b => ?_)
  simp only [Units.val_mul, diagonalZpow_val, diagonal_mul, mul_diagonal, submatrixPermGL_val_apply, Units.val_one, one_apply, Equiv.Perm.coe_one, id]
  split_ifs with q
  · simp [← q, σ, Pi.single_apply, Equiv.swap_apply_eq_iff]
  · simp
end PadicSections.G.FunctionFieldLanglands.Lo

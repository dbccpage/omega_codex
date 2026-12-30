import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.SymmetricDiagonalization
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section ortho
variable {K : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Int.transpose {U : Matrix ι ι K} (h : Int U) : Int Uᵀ := fun a b => h b a

theorem Blk.diagonal (s : ι → Bool) (e : ι → K) : Blk s (Matrix.diagonal e) := fun a b h => by
  rw [Matrix.diagonal_apply_ne _ fun e' => h (by rw [e'])]

theorem ortho (h2 : ‖(2 : K)‖ = 1) (s : ι → Bool) (A A' : Matrix ι ι K) (hAA : A * A' = 1) (hA : Aᵀ = A)
    (hB : Blk s A) (P : Set (Matrix ι ι K)) (hP : ∀ w ∈ P, IsNearIdentity w ∧ IsNearIdentity (A' * w * A)) :
    ∃ Y Y' : Matrix ι ι K, Y * Y' = 1 ∧ Blk s Y ∧ Blk s Y' ∧ Y' * A * Y'ᵀ = 1 ∧ ∀ w ∈ P, IsNearIdentity (Y' * w * Y) := by
  obtain ⟨U, V, hU, hV, hUV, -, hUb, hVb, hd⟩ := diag_main h2 s _ Finset.univ rfl A hA hB
    (fun a b h => by simp at h)
  have hVU : V * U = 1 := mul_eq_one_comm.mp hUV
  set D := U * A * Uᵀ with hD
  have hDd' : D = Matrix.diagonal fun i => D i i := by
    ext a b
    by_cases h : a = b
    · subst h; simp
    · rw [hd a b h, Matrix.diagonal_apply_ne _ h]
  obtain ⟨d, hdd⟩ : ∃ d : ι → K, d = fun i => D i i := ⟨_, rfl⟩
  have hDd : D = Matrix.diagonal d := by rw [hdd]; exact hDd'
  have hdi : ∀ i, D i i = d i := fun i => by rw [hdd]
  have hDinv : D * (Vᵀ * A' * V) = 1 := by
    have e : D * (Vᵀ * A' * V) = U * (A * ((V * U)ᵀ * (A' * V))) := by
      simp only [hD, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, hVU, Matrix.transpose_one, Matrix.one_mul, ← Matrix.mul_assoc A, hAA, Matrix.one_mul, hUV]
  have hd0 : ∀ i, d i ≠ 0 := fun i h => by
    have := congrFun (congrFun hDinv i) i
    rw [hDd, Matrix.diagonal_mul, h, zero_mul, Matrix.one_apply_eq] at this
    exact zero_ne_one this
  choose e he using fun i => IsAlgClosed.exists_pow_nat_eq (d i) two_pos
  have he0 : ∀ i, e i ≠ 0 := fun i h => hd0 i (by rw [← he i, h]; ring)
  have hDi : Matrix.diagonal (fun i => (d i)⁻¹) = Vᵀ * A' * V := by
    have h1 : Matrix.diagonal (fun i => (d i)⁻¹) * D = 1 := by
      rw [hDd, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; exact inv_mul_cancel₀ (hd0 i)
    calc _ = Matrix.diagonal (fun i => (d i)⁻¹) * (D * (Vᵀ * A' * V)) := by rw [hDinv, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  refine ⟨V * Matrix.diagonal e, Matrix.diagonal (fun i => (e i)⁻¹) * U, ?_, hVb.mul (Blk.diagonal s e),
    (Blk.diagonal s _).mul hUb, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal e), Matrix.diagonal_mul_diagonal]
    have : (fun i => e i * (e i)⁻¹) = fun _ => (1 : K) := funext fun i => mul_inv_cancel₀ (he0 i)
    rw [this, Matrix.diagonal_one, Matrix.one_mul, hVU]
  · have e1 : Matrix.diagonal (fun i => (e i)⁻¹) * U * A * (Matrix.diagonal (fun i => (e i)⁻¹) * U)ᵀ =
        Matrix.diagonal (fun i => (e i)⁻¹) * D * Matrix.diagonal (fun i => (e i)⁻¹) := by
      simp only [hD, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [e1, hDd, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i
    rw [← he i]; field_simp [he0 i]
  · intro w hw
    obtain ⟨h1, h2w⟩ := hP w hw
    have e2 : Matrix.diagonal (fun i => (e i)⁻¹) * U * w * (V * Matrix.diagonal e) =
        Matrix.diagonal (fun i => (e i)⁻¹) * (U * w * V) * Matrix.diagonal e := by
      simp only [Matrix.mul_assoc]
    rw [e2]
    refine geo (d := d) he0 (fun i => by rw [← he i, norm_pow]) (IsNearIdentity.conj hU hV hUV h1) ?_
    have e3 : Matrix.diagonal (fun i => (d i)⁻¹) * (U * w * V) * Matrix.diagonal d =
        Vᵀ * (A' * w * A) * Uᵀ := by
      rw [hDi, ← hDd, hD]
      have : Vᵀ * A' * V * (U * w * V) * (U * A * Uᵀ) = Vᵀ * A' * (V * U) * w * (V * U) * A * Uᵀ := by
        simp only [Matrix.mul_assoc]
      rw [this, hVU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [e3]
    refine IsNearIdentity.conj hV.transpose hU.transpose ?_ h2w
    rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
end ortho
end ArtinGaloisProofs.SchurConjugationElimination

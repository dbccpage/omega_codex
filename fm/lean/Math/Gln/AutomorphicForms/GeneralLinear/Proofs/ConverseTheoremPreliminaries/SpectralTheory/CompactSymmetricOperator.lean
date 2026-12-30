import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness

open Module.End
open scoped InnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.HilbertSchmidtCompactness

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem apply_apply_eq_zero_of_orthogonal_eigenspaces (J : V →L[ℂ] H) (A : V →ₗ[ℂ] V) (C : ℝ) (hd : DenseRange J) (hb : ∀ φ, ‖A φ‖ ≤ C * ‖J φ‖)
    (hs : ∀ φ ψ, inner ℂ (J (A φ)) (J ψ) = inner ℂ (J φ) (J (A ψ)))
    (hK : ∀ B : H →L[ℂ] V, IsCompactOperator (J ∘L B)) :
    (∀ c ≠ 0, FiniteDimensional ℂ (eigenspace A c)) ∧
      ∀ φ, (∀ c ≠ 0, ∀ e ∈ eigenspace A c, inner ℂ (J e) (J φ) = 0) → A (A φ) = 0 := by
  obtain ⟨B, hB⟩ : ∃ B : H →L[ℂ] V, ∀ φ, B (J φ) = A φ :=
    ⟨A.extendOfNorm (J : V →ₗ[ℂ] H), fun φ =>
      LinearMap.extendOfNorm_eq (f := A) (e := (J : V →ₗ[ℂ] H)) hd ⟨C, hb⟩ φ⟩
  obtain ⟨T, hT⟩ : ∃ T : H →L[ℂ] H, T = J ∘L B := ⟨_, rfl⟩
  have hTa : ∀ x, T x = J (B x) := fun x => by rw [hT]; rfl
  have hTc : IsCompactOperator T := by rw [hT]; exact hK B
  have hTs : T.IsSymmetric := by
    intro x y
    refine hd.induction_on₂ (p := fun x y => inner ℂ (T x) y = inner ℂ x (T y)) ?_ ?_ x y
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro φ ψ
      simp only [hTa, hB]
      exact hs φ ψ
  have hker : ∀ φ, J φ = 0 → A φ = 0 := fun φ h => by
    have := hb φ
    rw [h, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  refine ⟨fun c hc => ?_, fun φ hφ => ?_⟩
  · haveI := ContinuousLinearMap.finite_dimensional_eigenspace hTc c hc
    let g : eigenspace A c →ₗ[ℂ] eigenspace (T : H →ₗ[ℂ] H) c :=
      ((J : V →ₗ[ℂ] H).comp (eigenspace A c).subtype).codRestrict _ (fun e => by
        rw [mem_eigenspace_iff]
        have he := mem_eigenspace_iff.1 e.2
        simp [hTa, hB, he])
    refine Module.Finite.of_injective g ((injective_iff_map_eq_zero g).2 fun e he => ?_)
    have h1 : J e.1 = 0 := congrArg Subtype.val he
    have h2 := hker _ h1
    rw [mem_eigenspace_iff.1 e.2] at h2
    exact Subtype.ext ((smul_eq_zero.1 h2).resolve_left hc)
  · have hz : T (J φ) = 0 := by
      have hbot := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hTc hTs
      have hm : T (J φ) ∈ (⨆ μ, eigenspace (T : Module.End ℂ H) μ)ᗮ := by
        rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
        intro μ
        rw [Submodule.mem_orthogonal]
        intro z hz
        have hz' : T z = μ • z := mem_eigenspace_iff.1 hz
        have h1 : inner ℂ z (T (J φ)) = inner ℂ (T z) (J φ) := (hTs z (J φ)).symm
        rw [h1, hz', inner_smul_left]
        by_cases hμ : μ = 0
        · simp [hμ]
        · have hz2 : J (μ⁻¹ • B z) = z := by
            rw [map_smul, ← hTa, hz', smul_smul, inv_mul_cancel₀ hμ, one_smul]
          have he : μ⁻¹ • B z ∈ eigenspace A μ := by
            rw [mem_eigenspace_iff, ← hB, hz2, smul_smul, mul_inv_cancel₀ hμ, one_smul]
          have h3 := hφ μ hμ _ he
          rw [hz2] at h3
          rw [h3, mul_zero]
      rw [hbot] at hm
      exact (Submodule.mem_bot ℂ).1 hm
    have h4 : J (A φ) = 0 := by rw [← hB, ← hTa]; exact hz
    exact hker _ h4

end GeneralLinearForms.Proofs₂.HilbertSchmidtCompactness

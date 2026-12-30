import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IntermediateStatements

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPolynomial

noncomputable section

theorem c_bind_fix {k : Type} [Field k] {g : ℕ} (j : Fin g) (q : MvPolynomial (Fin g) k)
    (φ : MvPolynomial (Fin g) k) (hφ : φ ∈ MvPolynomial.supported k {l : Fin g | l < j}) :
    MvPolynomial.bind₁ (Function.update MvPolynomial.X j q) φ = φ := by
  rw [MvPolynomial.mem_supported] at hφ
  have : (MvPolynomial.bind₁ (Function.update MvPolynomial.X j q) : MvPolynomial (Fin g) k →+*
      MvPolynomial (Fin g) k) φ = (RingHom.id _) φ := by
    apply MvPolynomial.hom_congr_vars
    · ext a; simp
    · intro i hi _
      have hij : i ≠ j := by
        have := hφ hi; simp only [Set.mem_ofPred_eq] at this; exact ne_of_lt this
      simp [Function.update_of_ne hij]
    · rfl
  simpa using this

theorem triangularSubstitutionAutomorphism_holds : TriangularSubstitutionAutomorphism := by
  intro k _ g j κ φ hκ hφ
  set σ := MvPolynomial.bind₁ (Function.update MvPolynomial.X j (MvPolynomial.C κ * MvPolynomial.X j + φ))
  set τ := MvPolynomial.bind₁ (Function.update (MvPolynomial.X : Fin g → MvPolynomial (Fin g) k) j
    (MvPolynomial.C κ⁻¹ * (MvPolynomial.X j - φ)))
  have hστ : σ.comp τ = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i = j
    · subst hi
      simp only [AlgHom.comp_apply, τ, MvPolynomial.bind₁_X_right, Function.update_self, map_mul,
        map_sub, MvPolynomial.algHom_C, AlgHom.id_apply]
      rw [show σ φ = φ from c_bind_fix i _ φ hφ]
      simp only [σ, MvPolynomial.bind₁_X_right, Function.update_self, MvPolynomial.algebraMap_eq]
      rw [add_sub_cancel_right, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hκ, MvPolynomial.C_1, one_mul]
    · simp [σ, τ, Function.update_of_ne hi]
  have hτσ : τ.comp σ = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i = j
    · subst hi
      simp only [AlgHom.comp_apply, σ, MvPolynomial.bind₁_X_right, Function.update_self, map_mul,
        map_add, MvPolynomial.algHom_C, AlgHom.id_apply]
      rw [show τ φ = φ from c_bind_fix i _ φ hφ]
      simp only [τ, MvPolynomial.bind₁_X_right, Function.update_self, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hκ, MvPolynomial.C_1, one_mul, sub_add_cancel]
    · simp [σ, τ, Function.update_of_ne hi]
  refine ⟨fun P => ⟨τ P, ?_⟩, fun B hB => ?_⟩
  · have := congrArg (fun f => f P) hστ; simpa using this.symm
  · have h1 := congrArg (fun f => f B) hτσ
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at h1
    rw [← h1, hB]
    simp [τ]

end

end AbsoluteGrothendieck.UltrametricPolydiscs

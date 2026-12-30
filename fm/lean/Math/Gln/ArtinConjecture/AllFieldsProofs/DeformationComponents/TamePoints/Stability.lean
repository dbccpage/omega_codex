import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryFields.TameExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l5a_stab : ST.polynomialRootsGaloisStable (p := p) := by
  intro C w K a ha β hβ e σ hσ i
  have hfix : ∀ x ∈ K, σ x = x := fun x hx => hσ ⟨x, hx⟩
  have hp : Polynomial.map ((σ : PadicAlgCl p →+* PadicAlgCl p)) (FrobeniusPolyOfCoeffs C w a) = FrobeniusPolyOfCoeffs C w a := by
    simp only [FrobeniusPolyOfCoeffs, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, RingHom.coe_coe, map_mul, map_zpow₀, map_natCast, hfix _ (ha _)]
  have hroot : (FrobeniusPolyOfCoeffs C w a).eval (β i) = 0 := by
    rw [← hβ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h2 : (FrobeniusPolyOfCoeffs C w a).eval (σ (β i)) = 0 := by
    rw [← hp, Polynomial.eval_map]
    have := Polynomial.eval₂_at_apply (p := FrobeniusPolyOfCoeffs C w a) (σ : PadicAlgCl p →+* PadicAlgCl p) (β i)
    simp only [RingHom.coe_coe] at this
    rw [this, hroot, map_zero]
  rw [← hβ, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h2
  obtain ⟨i', -, hi'⟩ := h2
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi'
  exact ⟨i', by rw [map_pow, hi']⟩

end ArtinAllFieldsProofs.CrystallinePath

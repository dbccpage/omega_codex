import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicSpaces.DegreePreserved
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.c3

section dblg
variable {G Y H : Type} [Group G] [Group H] [AddCommGroup Y] [Module ℂ Y] (π : Representation ℂ G Y)

theorem dbl_fix (j : H →* G) (Kw : Subgroup H) (δ : H) (Kg : Subgroup G) {y : Y} (hy : ∀ k ∈ Kg, π k y = y)
    (h1 : ∀ u ∈ Kw, j u ∈ Kg)
    (h2 : ∀ k ∈ Kg, ∃ u ∈ Kw, ∃ k' ∈ Kg, k = j u * k' ∧ ∀ h, k' * j h = j h * k') :
    ∀ k ∈ Kg, π k (π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ j Kw δ) y) = π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ j Kw δ) y := by
  intro k hk
  by_cases hf : (MulAction.orbit Kw (δ : H ⧸ Kw)).Finite
  · unfold ArithmeticGroupCohomology.dbl
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, LinearMap.sum_apply, map_sum]
    simp only [Representation.asAlgebraHom_single, one_smul]
    obtain ⟨u, hu, k', hk', rfl, hc⟩ := h2 k hk
    have step : ∀ c : H ⧸ Kw, π (j u * k') (π (j c.out) y) = π (j ((⟨u, hu⟩ : Kw) • c).out) y := by
      intro c
      rw [← Module.End.mul_apply, ← map_mul, mul_assoc, hc, ← mul_assoc, map_mul, Module.End.mul_apply, hy k' hk', ← map_mul]
      obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul Kw (u * c.out)
      have e : ((⟨u, hu⟩ : Kw) • c) = (QuotientGroup.mk (u * c.out) : H ⧸ Kw) := by
        conv_lhs => rw [← QuotientGroup.out_eq' c]
        rfl
      rw [e, hv]
      simp only [map_mul, Module.End.mul_apply, hy _ (h1 _ v.2)]
    simp only [step]
    refine Finset.sum_nbij' (fun c => (⟨u, hu⟩ : Kw) • c) (fun c => (⟨u, hu⟩ : Kw)⁻¹ • c) ?_ ?_ ?_ ?_ ?_
    · intro c hc'
      rw [Set.Finite.mem_toFinset] at hc' ⊢
      exact MulAction.mem_orbit_of_mem_orbit _ hc'
    · intro c hc'
      rw [Set.Finite.mem_toFinset] at hc' ⊢
      exact MulAction.mem_orbit_of_mem_orbit _ hc'
    · intro c _; exact inv_smul_smul _ _
    · intro c _; simp
    · intro c _; rfl
  · unfold ArithmeticGroupCohomology.dbl
    rw [finsum_mem_eq_zero_of_infinite, map_zero, LinearMap.zero_apply, map_zero]
    refine Set.Infinite.mono (fun c hc => ⟨hc, ?_⟩) hf
    rw [Function.mem_support]
    intro h
    exact one_ne_zero (MonoidAlgebra.single_eq_zero.mp h)
end dblg
end ArtinGaloisProofs.c3

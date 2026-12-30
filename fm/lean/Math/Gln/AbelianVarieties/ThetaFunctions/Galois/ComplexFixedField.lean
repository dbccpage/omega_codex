import Mathlib

namespace TorusPolarisation.T

open Complex Matrix Filter Topology FreeAbelianGroup
section
variable {k : Type} [Field k]

theorem exists_ringAut_aeval_eq_aeval_equiv [Algebra k ℂ] {s : Set ℂ} (hs : IsTranscendenceBasis k ((↑) : s → ℂ))
    (τ : MvPolynomial s k ≃+* MvPolynomial s k) : ∃ ψ : RingAut ℂ, ∀ q,
      ψ (MvPolynomial.aeval ((↑) : s → ℂ) q) = MvPolynomial.aeval ((↑) : s → ℂ) (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (τ.trans hs.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem exists_ringAut_extending_embedding (e : k →+* ℂ) (σ : RingAut k) : ∃ ψ : RingAut ℂ, ∀ a, ψ (e a) = e (σ a) := by
  let := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k ℂ
  obtain ⟨ψ, h⟩ := exists_ringAut_aeval_eq_aeval_equiv hs (MvPolynomial.mapEquiv s σ)
  exact ⟨ψ, fun a => by simpa using! h (MvPolynomial.C a)⟩

variable [IsAlgClosed k] (e : k →+* ℂ)

theorem mem_range_embedding_of_isAlgebraic {x : ℂ} (h : @IsAlgebraic k ℂ _ _ e.toAlgebra x) : x ∈ e.range :=
  let _ := e.toAlgebra
  minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))

theorem mem_range_embedding_of_forall_fixed {x : ℂ} (h : ∀ ψ : RingAut ℂ, (∀ a, ψ (e a) = e a) → ψ x = x) : x ∈ e.range := by
  let := e.toAlgebra
  by_contra hx
  obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {x})
    (algebraicIndependent_unique_type_iff.2 fun ha => hx (mem_range_embedding_of_isAlgebraic e ha))
  let τ : MvPolynomial s k →ₐ[k] MvPolynomial s k := MvPolynomial.aeval fun i => -MvPolynomial.X i
  have inv : τ.comp τ = AlgHom.id _ _ := MvPolynomial.algHom_ext fun i => by simp [τ]
  obtain ⟨ψ, hψ⟩ := exists_ringAut_aeval_eq_aeval_equiv hs (AlgEquiv.ofAlgHom τ τ inv inv).toRingEquiv
  have a : ψ x = -x := by simpa [τ] using! hψ (MvPolynomial.X ⟨x, hxs rfl⟩)
  rw [h ψ fun a => by simpa [τ] using! hψ (MvPolynomial.C a), self_eq_neg] at a
  exact hx ⟨0, by rw [a, map_zero]⟩

end

end TorusPolarisation.T

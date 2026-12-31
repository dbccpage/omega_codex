import Mathlib

set_option autoImplicit false

open IntermediateField

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Weight

variable {F Ω X : Type} [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]

theorem exists_ringEquiv_extend (e : F ≃+* F) :
    ∃ τ : Ω ≃+* Ω, ∀ x, τ (algebraMap F Ω x) = algebraMap F Ω (e x) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F Ω
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let j := hs.1.aevalEquiv.toRingEquiv
  let e' := j.symm.trans ((MvPolynomial.mapEquiv s e).trans j)
  have hj : ∀ x, algebraMap _ Ω (j (.C x)) = algebraMap F Ω x := fun x => by simp [j]
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e', fun x => ?_⟩
  rw [← hj, ← hj, IsAlgClosure.equivOfEquiv_algebraMap]
  simp [e']

theorem exists_algEquiv_extend (L : IntermediateField F Ω) [Algebra.IsAlgebraic F L]
    (φ : L →ₐ[F] Ω) : ∃ τ : Ω ≃ₐ[F] Ω, ∀ x : L, τ x = φ x := by
  let E := algebraicClosure F Ω
  let i : L →ₐ[F] E := inclusion (le_algebraicClosure F Ω L)
  algebraize [i.toRingHom]
  let φ' : L →ₐ[F] E := φ.codRestrict E.toSubalgebra fun x =>
    (Algebra.IsIntegral.isIntegral x).map φ
  let e := AlgEquiv.ofBijective _ ((φ'.liftNormal E).normal_bijective F E E)
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_extend (Ω := Ω) e.toRingEquiv
  exact ⟨.ofRingEquiv (f := τ) fun x =>
    (hτ (algebraMap F E x)).trans (congrArg Subtype.val (e.commutes x)),
    fun x => (hτ (i x)).trans (congrArg Subtype.val (φ'.liftNormal_commutes E x))⟩

theorem finrank_adjoin_le_encard [CharZero F] [Finite X] {ψ : X → Ω}
    (hψ : ∀ x, IsIntegral F (ψ x)) {S : Set (X → Ω)} (hS : ∀ τ : Ω ≃ₐ[F] Ω, τ ∘ ψ ∈ S) :
    Module.finrank F (adjoin F (Set.range ψ)) ≤ S.encard := by
  have := finiteDimensional_adjoin (K := F) (S := Set.range ψ) (Set.forall_mem_range.2 hψ)
  choose τ hτ using exists_algEquiv_extend (adjoin F (Set.range ψ))
  rw [← AlgHom.card F _ Ω, ← ENat.card_eq_coe_fintype_card, ← Set.encard_univ]
  refine Set.encard_le_encard_of_injOn (f := fun φ => τ φ ∘ ψ) (fun φ _ => hS _)
    fun φ _ φ' _ e => adjoin_algHom_ext F ?_
  rintro _ ⟨x, rfl⟩
  rw [← hτ, ← hτ]
  exact congrFun e x

theorem natDegree_minpoly_le_encard [CharZero F] {α : Ω} (hα : IsIntegral F α) {S : Set Ω}
    (hS : ∀ τ : Ω ≃ₐ[F] Ω, τ α ∈ S) : (minpoly F α).natDegree ≤ S.encard := by
  have := finrank_adjoin_le_encard (ψ := fun _ : Unit => α) (S := Function.const Unit '' S)
    (fun _ => hα) fun τ => ⟨_, hS τ, rfl⟩
  rw [Set.range_const, adjoin.finrank hα] at this
  exact this.trans (Set.encard_image_le _ _)

end MainClauses.AnabelianReciprocity.ProP.Bound.Weight

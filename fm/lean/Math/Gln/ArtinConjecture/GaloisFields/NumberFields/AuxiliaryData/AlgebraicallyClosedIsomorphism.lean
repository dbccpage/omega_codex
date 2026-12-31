import Mathlib.FieldTheory.IsAlgClosed.Classification

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.b1_i3emb2
open Cardinal

lemma ext_equiv {R K L : Type} [Field R] [Field K] [Field L] [Algebra R K] [Algebra R L]
    [IsAlgClosed K] [IsAlgClosed L] (hR : #R ≤ ℵ₀) (hK : ℵ₀ < #K) (hKL : #K = #L) :
    ∃ φ : K ≃+* L, ∀ r : R, φ (algebraMap R K r) = algebraMap R L r := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have hL : ℵ₀ < #L := hKL ▸ hK
  have cs := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hR hK
  have ct := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hR hL
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.1 (cs.symm.trans (hKL.trans ct))
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let E : Algebra.adjoin R (Set.range ((↑) : s → K)) ≃ₐ[R] Algebra.adjoin R (Set.range ((↑) : t → L)) :=
    hs.1.aevalEquiv.symm.trans ((AlgEquiv.ofAlgHom (MvPolynomial.rename e) (MvPolynomial.rename e.symm)
      (by ext; simp) (by ext; simp)).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K L E.toRingEquiv, fun r => ?_⟩
  rw [IsScalarTower.algebraMap_apply R (Algebra.adjoin R (Set.range ((↑) : s → K))) K,
    IsAlgClosure.equivOfEquiv_algebraMap, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
    ← IsScalarTower.algebraMap_apply]

end ArtinGaloisProofs.b1_i3emb2

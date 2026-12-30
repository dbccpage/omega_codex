import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ModelTensorInjectivity

open Cardinal

theorem exists_ringEquiv_extending_of_uncountable_of_mk_eq {k1 k1' KK KK' : Type} [Field k1] [Field k1'] [Field KK] [Field KK']
    [Algebra k1 KK] [Algebra k1' KK'] [IsAlgClosed KK] [IsAlgClosed KK'] [Countable k1]
    [Countable k1'] [Uncountable KK] (hc : #KK = #KK') (e0 : k1 ≃+* k1') :
    ∃ ρ : KK ≃+* KK', ∀ c : k1, ρ (algebraMap k1 KK c) = algebraMap k1' KK' (e0 c) := by
  letI : Algebra k1 KK' := ((algebraMap k1' KK').comp e0.toRingHom).toAlgebra
  have hinj : Function.Injective (algebraMap k1 KK') :=
    (algebraMap k1' KK').injective.comp e0.injective
  haveI : FaithfulSMul k1 KK' := (faithfulSMul_iff_algebraMap_injective k1 KK').2 hinj
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k1 KK
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis k1 KK'
  have hK : ℵ₀ < #KK := aleph0_lt_mk_iff.2 inferInstance
  have hK' : ℵ₀ < #KK' := hc ▸ hK
  have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    (mk_le_aleph0 (α := k1)) hK
  have h2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs'
    (mk_le_aleph0 (α := k1)) hK'
  obtain ⟨e⟩ := Cardinal.eq.1 (h1.symm.trans (hc.trans h2))
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs'
  let eA : Algebra.adjoin k1 (Set.range ((↑) : s → KK)) ≃ₐ[k1]
      Algebra.adjoin k1 (Set.range ((↑) : s' → KK')) :=
    hs.1.aevalEquiv.symm.trans ((AlgEquiv.ofAlgHom (MvPolynomial.rename e)
      (MvPolynomial.rename e.symm) (by ext; simp) (by ext; simp)).trans hs'.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv KK KK' eA.toRingEquiv, fun c => ?_⟩
  have h3 : algebraMap k1 KK c = algebraMap (Algebra.adjoin k1 (Set.range ((↑) : s → KK))) KK
      (algebraMap k1 _ c) := rfl
  rw [h3, IsAlgClosure.equivOfEquiv_algebraMap]
  show algebraMap _ KK' (eA (algebraMap k1 _ c)) = _
  rw [eA.commutes]
  rfl

end ModelTensorInjectivity
end G
end PadicSections

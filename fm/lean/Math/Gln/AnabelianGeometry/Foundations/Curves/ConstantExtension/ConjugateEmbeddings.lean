import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Cardinal

theorem exists_ringEquiv_algebraMap_of_cardinal_eq {R K L : Type} [CommRing R] [IsDomain R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [IsAlgClosed K] [IsAlgClosed L]
    (hK : Function.Injective (algebraMap R K)) (hL : Function.Injective (algebraMap R L))
    (hR : #R ≤ ℵ₀) (hKu : ℵ₀ < #K) (hKL : #K = #L) :
    ∃ e : K ≃+* L, ∀ r : R, e (algebraMap R K r) = algebraMap R L r := by
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 hK
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 hL
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis R L
  have h1 : #K = #s := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hR hKu
  have h2 : #L = #s' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs' hR
    (hKL ▸ hKu)
  obtain ⟨e0⟩ := Cardinal.eq.1 (h1.symm.trans (hKL.trans h2))
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs'
  let E : Algebra.adjoin R (Set.range ((↑) : s → K)) ≃ₐ[R] Algebra.adjoin R (Set.range ((↑) : s' → L)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e0).trans hs'.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K L E.toRingEquiv, fun r => ?_⟩
  have : algebraMap R K r = algebraMap (Algebra.adjoin R (Set.range ((↑) : s → K))) K
      (algebraMap R _ r) := rfl
  rw [this, IsAlgClosure.equivOfEquiv_algebraMap]
  simp

end G
end PadicSections

namespace PadicSections
namespace G

open Cardinal

theorem exists_ringEquiv_comp_eq_of_countable {R K : Type} [CommRing R] [IsDomain R] [Field K] [IsAlgClosed K]
    (f g : R →+* K) (hf : Function.Injective f) (hg : Function.Injective g)
    (hR : #R ≤ ℵ₀) (hK : ℵ₀ < #K) : ∃ τ : K ≃+* K, ∀ r : R, τ (f r) = g r :=
  @exists_ringEquiv_algebraMap_of_cardinal_eq R K K _ _ _ _ f.toAlgebra g.toAlgebra _ _ hf hg hR hK rfl

end G
end PadicSections

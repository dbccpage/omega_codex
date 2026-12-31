import Mathlib.FieldTheory.IsAlgClosed.Classification

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Cardinal

theorem exists_ringEquiv_extending_of_cardinalMk_eq {K L M : Type} [Field K] [Field L] [Field M] [IsAlgClosed L] [IsAlgClosed M]
    [Countable K] (hL : ℵ₀ < #L) (hLM : #L = #M) (f : K →+* L) (g : K →+* M) :
    ∃ τ : L ≃+* M, ∀ c, τ (f c) = g c := by
  let _ : Algebra K L := f.toAlgebra
  let _ : Algebra K M := g.toAlgebra
  have _ : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr f.injective
  have _ : FaithfulSMul K M := (faithfulSMul_iff_algebraMap_injective K M).mpr g.injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K M
  have hK : #K ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have h1 : #L = #s := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hK hL
  have h2 : #M = #t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hK (hLM ▸ hL)
  obtain ⟨e⟩ := Cardinal.eq.1 (h1.symm.trans (hLM.trans h2))
  let e' : Algebra.adjoin K (Set.range ((↑) : s → L)) ≃ₐ[K]
      Algebra.adjoin K (Set.range ((↑) : t → M)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv K e).trans ht.1.aevalEquiv)
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨IsAlgClosure.equivOfEquiv L M e'.toRingEquiv, fun c => ?_⟩
  have := IsAlgClosure.equivOfEquiv_algebraMap L M e'.toRingEquiv (algebraMap K _ c)
  have ha : algebraMap (Algebra.adjoin K (Set.range ((↑) : s → L))) L
      (algebraMap K _ c) = f c := rfl
  have hb : algebraMap (Algebra.adjoin K (Set.range ((↑) : t → M))) M
      (e'.toRingEquiv (algebraMap K _ c)) = g c := by
    simp only [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
    rfl
  rw [ha, hb] at this
  exact this

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

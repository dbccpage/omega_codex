import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Defs

noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG

theorem oFix : FixedAlgebraicElement := by
  intro F _ _ _ M z hz hfix
  haveI : CharZero M := (algebraMap M F).charZero
  let A := algebraicClosure M F
  haveI : Algebra.IsSeparable M A := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : IsGalois M A := {}
  have hzA : z ∈ A := mem_algebraicClosure_iff.2 hz
  have hext : ∀ s : A ≃ₐ[M] A, ∃ τ : F ≃+* F, ∀ a : A, τ a = s a := by
    intro s
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis A F
    haveI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
    let e : Algebra.adjoin A (Set.range ((↑) : t → F)) ≃+* Algebra.adjoin A (Set.range ((↑) : t → F)) :=
      ht.1.aevalEquiv.symm.toRingEquiv.trans
        ((MvPolynomial.mapEquiv t s.toRingEquiv).trans ht.1.aevalEquiv.toRingEquiv)
    refine ⟨IsAlgClosure.equivOfEquiv F F e, fun a => ?_⟩
    have h1 : (a : F) = algebraMap (Algebra.adjoin A (Set.range ((↑) : t → F))) F
        (algebraMap A _ a) := rfl
    have h2 : ((s a : A) : F) = algebraMap (Algebra.adjoin A (Set.range ((↑) : t → F))) F
        (algebraMap A _ (s a)) := rfl
    rw [h1, h2, IsAlgClosure.equivOfEquiv_algebraMap]
    congr 1
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
      AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  have hmem : (⟨z, hzA⟩ : A) ∈ Set.range (algebraMap M A) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro s
    obtain ⟨τ, hτ⟩ := hext s
    apply Subtype.val_injective
    rw [← hτ]
    refine hfix τ fun y hy => ?_
    have := hτ (algebraMap M A ⟨y, hy⟩)
    rw [AlgEquiv.commutes] at this
    exact this
  obtain ⟨y, hy⟩ := hmem
  have hyz : (y : F) = z := congrArg Subtype.val hy
  rw [← hyz]
  exact y.2

end MumfordTateTateForms.LU

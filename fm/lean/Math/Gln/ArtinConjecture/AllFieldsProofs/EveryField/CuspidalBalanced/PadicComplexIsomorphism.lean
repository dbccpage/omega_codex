import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Cardinal
namespace ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B

theorem mk_padic_le (p : ℕ) [Fact p.Prime] : #ℚ_[p] ≤ 𝔠 := by
  have h1 : #ℚ_[p] ≤ #(CauSeq ℚ (padicNorm p)) := by
    show #(CauSeq.Completion.Cauchy (padicNorm p)) ≤ _
    exact Cardinal.mk_quotient_le
  have h2 : #(CauSeq ℚ (padicNorm p)) ≤ #(ℕ → ℚ) := Cardinal.mk_subtype_le _
  have h3 : #(ℕ → ℚ) = 𝔠 := by
    rw [Cardinal.mk_arrow, Cardinal.mkRat, Cardinal.mk_nat]
    simp [Cardinal.aleph0_power_aleph0]
  exact h1.trans (h2.trans h3.le)

theorem continuum_le_mk_padic (p : ℕ) [Fact p.Prime] : 𝔠 ≤ #ℚ_[p] := by
  have hP : Perfect (Set.univ : Set ℚ_[p]) := by
    have := (PerfectSpace.univ_preperfect (α := ℚ_[p])).perfect_closure
    rwa [closure_univ] at this
  obtain ⟨f, -, -, hf⟩ := Perfect.exists_nat_bool_injection hP Set.univ_nonempty
  calc 𝔠 = #(ℕ → Bool) := by
        rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
        simp [Cardinal.two_power_aleph0]
    _ ≤ #ℚ_[p] := Cardinal.mk_le_of_injective hf

theorem mk_padicAlgCl (p : ℕ) [Fact p.Prime] : #(PadicAlgCl p) = 𝔠 := by
  apply le_antisymm
  · refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans ?_
    exact max_le (mk_padic_le p) Cardinal.aleph0_le_continuum
  · exact (continuum_le_mk_padic p).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective)

theorem countable_adjoin {O : Type} [CommRing O] (X : Set O) (hX : X.Countable) :
    (Algebra.adjoin ℤ X : Set O).Countable := by
  have hXc : Countable X := hX.to_subtype
  have hM : Countable (MvPolynomial X ℤ) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    refine MvPolynomial.cardinalMk_le_max.trans (max_le (max_le ?_ ?_) le_rfl)
    · exact Cardinal.mk_int.le
    · exact Cardinal.mk_le_aleph0_iff.2 hXc
  rw [Algebra.adjoin_eq_range, AlgHom.coe_range]
  exact Set.countable_range _

theorem exists_iota {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] (j : O →+* PadicAlgCl p)
    (κ : O →+* ℂ) (hj : Function.Injective j) (hκ : Function.Injective κ) (X : Set O) (hX : X.Countable) :
    ∃ ι' : PadicAlgCl p ≃+* ℂ, ∀ x ∈ X, ι' (j x) = κ x := by
  classical
  set S : Subalgebra ℤ O := Algebra.adjoin ℤ X with hSdef
  have : Countable S := (countable_adjoin X hX).to_subtype
  let fK : S →+* PadicAlgCl p := j.comp S.val.toRingHom
  let fL : S →+* ℂ := κ.comp S.val.toRingHom
  let _ : Algebra S (PadicAlgCl p) := fK.toAlgebra
  let _ : Algebra S ℂ := fL.toAlgebra
  have iK : Function.Injective (algebraMap S (PadicAlgCl p)) := hj.comp Subtype.val_injective
  have iL : Function.Injective (algebraMap S ℂ) := hκ.comp Subtype.val_injective
  have : FaithfulSMul S (PadicAlgCl p) := (faithfulSMul_iff_algebraMap_injective S _).2 iK
  have : FaithfulSMul S ℂ := (faithfulSMul_iff_algebraMap_injective S _).2 iL
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis S (PadicAlgCl p)
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis S ℂ
  have hR : #S ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.2 inferInstance
  have hK : #(PadicAlgCl p) = #s :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hR
      (by rw [mk_padicAlgCl]; exact Cardinal.aleph0_lt_continuum)
  have hL : #ℂ = #t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hR
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  have hst : #s = #t := by rw [← hK, ← hL, mk_padicAlgCl, Cardinal.mk_complex]
  obtain ⟨e⟩ := Cardinal.eq.1 hst
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let eA : Algebra.adjoin S (Set.range (Subtype.val : s → PadicAlgCl p)) ≃ₐ[S]
      Algebra.adjoin S (Set.range (Subtype.val : t → ℂ)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv S e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv (PadicAlgCl p) ℂ eA.toRingEquiv, fun x hx => ?_⟩
  let x' : S := ⟨x, Algebra.subset_adjoin hx⟩
  have h1 : j x = algebraMap S (PadicAlgCl p) x' := rfl
  have h2 : κ x = algebraMap S ℂ x' := rfl
  rw [h1, h2, IsScalarTower.algebraMap_apply S (Algebra.adjoin S (Set.range (Subtype.val : s → PadicAlgCl p)))
    (PadicAlgCl p), IsAlgClosure.equivOfEquiv_algebraMap, AlgEquiv.coe_ringEquiv,
    AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]

end ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B

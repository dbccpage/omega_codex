import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part01

noncomputable section
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
open Cardinal in
theorem nonempty_padicAlgCl_ringEquiv_complex₃ (p : ℕ) [Fact p.Prime] : Nonempty (PadicAlgCl p ≃+* ℂ) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _)) (Cardinal.eq.1 (mk_complex ▸ le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le (mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))) aleph0_le_continuum)) (continuum_le_cardinal_of_module ℚ_[p] _)))
theorem exists_ringEquiv_lift_to_algClosed {A P : Type} [Field A] [Field P] [IsAlgClosed P] (ι : A →+* P) (g₀ : A ≃+* A) : ∃ g : P ≃+* P, ∀ z, g (ι z) = ι (g₀ z) := by
  let _ := ι.toAlgebra
  obtain ⟨v, hv⟩ := exists_isTranscendenceBasis A P
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hv
  let f := (hv.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv _ g₀)).trans hv.1.aevalEquiv.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv P P f, fun z => (IsAlgClosure.equivOfEquiv_algebraMap P P f (algebraMap A _ z)).trans ?_⟩
  have : f (algebraMap A _ z) = algebraMap A _ (g₀ z) := by
    refine Eq.trans (congrArg hv.1.aevalEquiv ?_) (hv.1.aevalEquiv.commutes _)
    exact (congrArg (MvPolynomial.map g₀.toRingHom) (hv.1.aevalEquiv.symm.commutes z)).trans (MvPolynomial.map_C _ _)
  rw [this]; rfl
theorem exists_ringEquiv_comp_eq_of_normal {F A P : Type} [Field F] [Field A] [Algebra F A] [Normal F A] [Field P] (φ ψ : A →+* P) (h : ψ.comp (algebraMap F A) = φ.comp (algebraMap F A)) :
    ∃ g : A ≃+* A, ∀ a, φ (g a) = ψ a := by
  let _ := φ.toAlgebra
  let _ := (φ.comp (algebraMap F A)).toAlgebra
  have : IsScalarTower F A P := .of_algebraMap_eq fun _ => rfl
  let ψ' : A →ₐ[F] P := ⟨ψ, RingHom.congr_fun h⟩
  exact ⟨(ψ'.restrictNormal' A).toRingEquiv, fun a => ψ'.restrictNormal_commutes A a⟩
theorem exists_ringHom_extending_of_isAlgebraic {E A P : Type} [Field E] [Field A] [Algebra E A] [Algebra.IsAlgebraic E A] [Field P] [IsAlgClosed P] (J : E →+* P) : ∃ f : A →+* P, ∀ x, f (algebraMap E A x) = J x :=
  let _ := J.toAlgebra
  ⟨(IsAlgClosed.lift : A →ₐ[E] P).toRingHom, (IsAlgClosed.lift : A →ₐ[E] P).commutes⟩
theorem exists_ringEquiv_factor_embedding {E C P : Type} [Field E] [Algebra ℚ E] [Algebra.IsAlgebraic ℚ E] [Field C] [IsAlgClosed C] [Field P] [IsAlgClosed P] (v : E →+* C) (J : E →+* P) (w : C →+* P) :
    ∃ τ : C ≃+* C, ∀ x, w (τ (v x)) = J x := by
  obtain ⟨ι, a⟩ := exists_ringHom_extending_of_isAlgebraic (A := AlgebraicClosure E) v
  obtain ⟨f, b⟩ := exists_ringHom_extending_of_isAlgebraic (A := AlgebraicClosure E) J
  have : IsAlgClosure ℚ (AlgebraicClosure E) := ⟨inferInstance, .trans _ E _⟩
  obtain ⟨g, c⟩ := exists_ringEquiv_comp_eq_of_normal (F := ℚ) (w.comp ι) f (RingHom.ext_rat _ _)
  obtain ⟨τ, d⟩ := exists_ringEquiv_lift_to_algClosed ι g
  exact ⟨τ, fun x => by rw [← a, d, ← b, ← c]; rfl⟩
theorem fourthReduction_of_hypothesis (oe : OE) : KA := by
  intro E O d h l _
  let i : O →+* E := O.subtype.codRestrict E fun t => ((h _).1 t.2).1
  have e := (oe E O d h).2 ℂ_[l]
  have : NumberField E := .of_module_finite ℚ _
  refine ⟨.of_surjective (fun J : E →+* ℂ_[l] => J.comp i) fun j => (e j).imp fun J o => RingHom.ext fun t => o t _ rfl, fun j => ?_⟩
  obtain ⟨J, o⟩ := e j
  obtain ⟨κ⟩ := nonempty_padicAlgCl_ringEquiv_complex₃ l
  obtain ⟨τ, b⟩ := exists_ringEquiv_factor_embedding (algebraMap E ℂ) J ((algebraMap (PadicAlgCl l) ℂ_[l]).comp κ.symm.toRingHom)
  exact ⟨κ.trans τ.symm, fun t => (o t (i t) rfl).symm.trans (b (i t)).symm⟩
end ProPGrothendieck.GrothendieckReductions.S

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.PointStatements

namespace PadicSections
namespace G

open PadicSections.B Polynomial

theorem isAlgebraic_adjoin_of_transcendental₈ {k F : Type} [Field k] [Field F] [Algebra k F] (hF : IsFunField k F)
    {a : F} (ha : Transcendental k a) (s : F) :
    IsAlgebraic (Algebra.adjoin k {a}) s := by
  by_contra h
  have hx : AlgebraicIndependent k (fun _ : Unit => a) :=
    algebraicIndependent_unique_type_iff.mpr ha
  have h2 : AlgebraicIndependent k (fun o : Option Unit => o.elim s (fun _ : Unit => a)) := by
    rw [hx.option_iff_transcendental s, Set.range_const]
    exact h
  have htr : Algebra.trdeg k F = 1 := by
    obtain ⟨x, hx, halg⟩ := hF.2.1
    have hb : IsTranscendenceBasis k (fun _ : Unit => x) := by
      rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
      refine ⟨algebraicIndependent_unique_type_iff.mpr hx, ?_⟩
      rw [Set.range_const]
      exact IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
    rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one]
  have hle := h2.cardinalMk_le_trdeg
  rw [htr, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_unit] at hle
  norm_num at hle


theorem not_transcendental_of_ker_ne_bot {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]
    (hF : IsFunField k F) (A : Subalgebra k F) (ψ : A →ₐ[k] K₁) (s a : A) (hs : s ≠ 0)
    (hψs : ψ s = 0) (ha : Transcendental k (ψ a)) : False := by
  have haF : Transcendental k (a : F) := by
    intro h
    exact ha (IsAlgebraic.algHom ψ ((isAlgebraic_algHom_iff A.val Subtype.val_injective).mp h))
  set R := Algebra.adjoin k {(a : F)} with hR
  have hRA : R ≤ A := Algebra.adjoin_le (Set.singleton_subset_iff.mpr a.2)
  obtain ⟨p, hp0, hp⟩ := isAlgebraic_adjoin_of_transcendental₈ hF haF (s : F)
  obtain ⟨q, hpq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h
    apply hnd
    rw [map_zero, sub_zero]
    exact X_dvd_iff.mpr h
  have hsF : (s : F) ≠ 0 := fun h => hs (Subtype.ext h)
  have hqs : aeval (s : F) q = 0 := by
    rw [hpq, map_mul, map_pow] at hp
    simpa [hsF] using hp
  let ι : R →+* A := (Subalgebra.inclusion hRA).toRingHom
  have hι : ∀ r : R, ((ι r : A) : F) = (r : F) := fun r => rfl
  have hA : q.eval₂ ι s = 0 := by
    apply Subtype.val_injective
    have := Polynomial.hom_eval₂ q ι A.val.toRingHom s
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at this
    rw [this, ZeroMemClass.coe_zero]
    show eval₂ (algebraMap R F) (s : F) q = 0
    exact hqs
  have hθ : ψ (ι (q.coeff 0)) = 0 := by
    have := Polynomial.hom_eval₂ q ι ψ.toRingHom s
    rw [hA, map_zero] at this
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψs] at this
    rw [this, eval₂_at_zero]
    rfl
  obtain ⟨f, hf⟩ : (q.coeff 0 : F) ∈ Set.range (aeval (a : F) : k[X] →ₐ[k] F) := by
    have hmem : ∀ y ∈ Algebra.adjoin k {(a : F)}, y ∈ Set.range (aeval (a : F) : k[X] →ₐ[k] F) := by
      intro y hy
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨g, hg⟩ := hy
      exact ⟨g, hg⟩
    exact hmem _ (q.coeff 0).2
  have hf0 : f ≠ 0 := by
    rintro rfl
    apply hq0
    apply Subtype.val_injective
    simpa using hf.symm
  have hιf : ι (q.coeff 0) = aeval a f := by
    apply Subtype.val_injective
    rw [hι, ← hf]
    simp
  apply ha
  refine ⟨f, hf0, ?_⟩
  rw [aeval_algHom_apply, ← hιf]
  exact hθ

theorem nonInjectiveMapValuedInConstants_holds : NonInjectiveMapValuedInConstants := by
  intro k F K₁ _ _ _ _ _ _ hF hK q b ψ hψ
  have key : ∀ x : Algebra.adjoin k (Set.range b), ψ x ∈ (⊥ : Subalgebra k K₁) := by
    intro x
    rw [Algebra.mem_bot]
    by_contra hx
    have htr : Transcendental k (ψ x) := fun h => hx (hK.2.2 _ h)
    simp only [Function.Injective, not_forall] at hψ
    obtain ⟨u, v, huv, hne⟩ := hψ
    exact not_transcendental_of_ker_ne_bot hF _ ψ (u - v) x (sub_ne_zero.mpr hne) (by rw [map_sub, huv, sub_self]) htr
  refine ⟨(Algebra.botEquiv k K₁).toAlgHom.comp (ψ.codRestrict ⊥ key), fun x => ?_⟩
  have e := (Algebra.botEquiv k K₁).symm_apply_apply (ψ.codRestrict ⊥ key x)
  have e2 := congrArg Subtype.val e
  rw [Algebra.botEquiv_symm_apply] at e2
  simpa using e2.symm

end G
end PadicSections

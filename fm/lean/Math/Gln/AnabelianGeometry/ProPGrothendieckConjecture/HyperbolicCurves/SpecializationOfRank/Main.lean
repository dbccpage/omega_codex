import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Cardinal

theorem rank_adjoin_countable_le_aleph0 (k C : Type) [Field k] [Field C] [Algebra k C] (A : Set C) (hA : A.Countable) :
    Module.rank k (Algebra.adjoin k A) ≤ ℵ₀ := by
  have : Countable A := hA.to_subtype
  have h1 : Module.rank k (MvPolynomial A k) ≤ ℵ₀ := by
    rw [← (MvPolynomial.basisMonomials A k).mk_eq_rank'']
    exact mk_le_aleph0
  refine le_trans ?_ h1
  rw [Algebra.adjoin_eq_range]
  exact LinearMap.rank_le_of_surjective (MvPolynomial.aeval (R := k) ((↑) : A → C)).rangeRestrict.toLinearMap
    (AlgHom.rangeRestrict_surjective _)

theorem nonempty_algHom_field_of_rank_le_aleph0 (k K : Type) [Field k] [IsAlgClosed k] [Uncountable k] [Field K] [Algebra k K]
    (h1 : Module.rank k K ≤ ℵ₀) : Nonempty (K →ₐ[k] k) := by
  have h2 : Algebra.IsAlgebraic k K := ⟨fun x => by
    by_contra hx
    have h3 := (Transcendental.linearIndependent_sub_inv hx).cardinal_le_rank
    exact absurd (h3.trans h1) (not_le.2 (aleph0_lt_mk_iff.2 inferInstance))⟩
  exact ⟨IsAlgClosed.lift⟩

theorem nonempty_algHom_ring_of_rank_le_aleph0 (k R : Type) [Field k] [IsAlgClosed k] [Uncountable k] [CommRing R] [Nontrivial R] [Algebra k R]
    (h : Module.rank k R ≤ ℵ₀) : Nonempty (R →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  obtain ⟨f⟩ := nonempty_algHom_field_of_rank_le_aleph0 k (R ⧸ m) ((LinearMap.rank_le_of_surjective (Ideal.Quotient.mkₐ k m).toLinearMap
      (Ideal.Quotient.mkₐ_surjective k m)).trans h)
  exact ⟨f.comp (Ideal.Quotient.mkₐ k m)⟩

theorem countableConstantsSpecialise_holds : CountableConstantsSpecialise := fun k C _ _ _ _ _ A hA => nonempty_algHom_ring_of_rank_le_aleph0 k _ (rank_adjoin_countable_le_aleph0 k C A hA)

end ProPGrothendieck.HyperbolicCurves

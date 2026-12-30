import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.FiniteValuationRings

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open IntermediateField IntermediateField.algebraAdjoinAdjoin

theorem finite_zeros_valuationSubring {k K : Type} [Field k] [Field K] [Algebra k K] (t : K) (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ K] [Algebra.IsSeparable k⟮t⟯ K] :
    {v : ValuationSubring K | (∀ a : k, algebraMap k K a ∈ v) ∧ v.valuation t < 1}.Finite := by
  let A := Algebra.adjoin k {t}
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective
    (Polynomial.algEquivOfTranscendental k t ht).toRingHom (AlgEquiv.surjective _)
  have : IsDedekindDomain A := inferInstance
  let O := integralClosure A K
  have : IsDedekindDomain O := integralClosure.isDedekindDomain A k⟮t⟯ K
  have : IsFractionRing O K := IsIntegralClosure.isFractionRing_of_finite_extension A k⟮t⟯ K O
  let f : O →+* K := algebraMap O K
  have hf : Function.Injective f := Subtype.val_injective
  have hfrac : ∀ x : K, ∃ b c : O, c ≠ 0 ∧ x = f b / f c := fun x => by
    obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := O) x
    exact ⟨b, c, nonZeroDivisors.ne_zero hc, rfl⟩
  let tA : A := ⟨t, Algebra.subset_adjoin rfl⟩
  let t0 : O := ⟨t, isIntegral_algebraMap (x := tA)⟩
  have ht0 : t0 ≠ 0 := fun h => ht (by
    have : t = 0 := congrArg Subtype.val h
    rw [this]; exact isAlgebraic_zero)
  refine (finite_valuationSubring_valuation_lt_one f hf hfrac t0 ht0).subset ?_
  rintro v ⟨hk, hv⟩
  refine ⟨?_, hv⟩
  intro o
  let S : Subalgebra k K := { v.toSubring.toSubsemiring with algebraMap_mem' := hk }
  have hAS : A ≤ S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ((v.valuation_le_one_iff t).1 hv.le))
  have hA : ∀ a : A, (a : K) ∈ v := fun a => hAS a.2
  let : Algebra A v := (RingHom.codRestrict (algebraMap A K) v hA).toAlgebra
  have : IsScalarTower A v K := IsScalarTower.of_algebraMap_eq (fun a => rfl)
  have hint : IsIntegral v (o : K) := (o.2 : IsIntegral A (o : K)).tower_top
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := v) (K := K)).1 hint
  show (o : K) ∈ v
  rw [← hw]
  exact w.2

end Hzk
end G
end PadicSections

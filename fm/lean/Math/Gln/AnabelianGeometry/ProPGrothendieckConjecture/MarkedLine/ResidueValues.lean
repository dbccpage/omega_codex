import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CrossRatios
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.DecompositionGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.NumberFieldCase

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField Polynomial
theorem exists_algebraicClosure_valuation_sub_lt_one {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (d : Algebra.trdeg K Ω = 1) {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) {y} (m : y ∈ V) :
    ∃ c : algebraicClosure K Ω, V.valuation (y - c) < 1 := by_contra fun n => by
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have c : ∀ c : algebraicClosure K Ω, c.1 ∈ V := fun c => v.2 _ (mem_algebraicClosure_iff.1 c.2)
  have u : ∀ q : (algebraicClosure K Ω)[X], (aeval y q)⁻¹ ∈ V := fun q => by
    rw [(IsAlgClosed.splits q).eq_prod_roots, map_mul, mul_inv, aeval_C, map_multiset_prod, ← Multiset.prod_map_inv', Multiset.map_map, Multiset.map_map]
    refine mul_mem (c _⁻¹) (multiset_prod_mem _ fun z o => ?_)
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 o
    simpa using not_not.1 (not_or.1 (mt (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).2 (not_exists.1 n a))).2
  have := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero d K⟮y⟯ (trdeg_ne_zero_iff.2 ⟨⟨AdjoinSimple.gen K y, fun o => n ⟨⟨y, mem_algebraicClosure_iff.2 (isAlgebraic_iff.1 o :)⟩, by simp⟩⟩⟩)
  refine v.1 (top_unique fun z _ => mem_valuationSubring_of_isIntegral_base (K := K⟮y⟯) V (fun w => ?_) (Algebra.IsIntegral.isIntegral z))
  obtain ⟨a, b, e⟩ := (mem_adjoin_simple_iff K w.1).1 w.2
  rw [show algebraMap _ Ω w = _ from e, div_eq_mul_inv, ← aeval_map_algebraMap (algebraicClosure K Ω) y b]
  exact mul_mem (HigherDimensionalSources.aeval_mem_valuationSubring₅ (fun c => v.2 _ (isAlgebraic_algebraMap c)) m a) (u _)
theorem rationalPointDecomposition_holds : RationalPointDecomposition := by
  intro K Ω _ _ _ _ _ F D V cv
  have := cv.2.2.2.1
  have d := (hs_tr F).symm.trans cv.2.1
  refine ⟨fun v _ => exists_algebraicClosure_valuation_sub_lt_one d v, fun ⟨v, _, t⟩ σ => ?_, fun f f0 => (em (IsAlgebraic K f)).elim (fun a => Set.finite_empty.subset fun W ⟨w, n⟩ => n (((W.valuation_le_one_iff f).2
    (mem_valuationSubring_of_isIntegral_base W w a.isIntegral)).eq_of_not_lt fun l => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).elim f0 (· (mem_valuationSubring_of_isIntegral_base W w a.inv.isIntegral)))) fun a => (ProSigmaFreeGroups.finite_placesOverZeroOneInfinity cv a).subset fun W ⟨w, n⟩ => ⟨w, fun o => n o.1⟩⟩
  let i := (algebraMap (algebraicClosure K Ω) Ω).codRestrict V fun c => v.2 _ (mem_algebraicClosure_iff.1 c.2)
  have z : ∀ a b : V, V.valuation (a - b) < 1 → IsLocalRing.residue V a = IsLocalRing.residue V b := fun a b h => Ideal.Quotient.eq.2 ((V.valuation_lt_one_iff _).2 h)
  let e := RingEquiv.ofBijective ((IsLocalRing.residue V).comp i) ⟨RingHom.injective _, IsLocalRing.residue_surjective.forall.2 fun y => (exists_algebraicClosure_valuation_sub_lt_one d v y.2).imp fun c h => (z y (i c) h).symm⟩
  obtain ⟨r, r1, r2⟩ : ∃ r : V →+* algebraicClosure K Ω, (∀ c, r (i c) = c) ∧ ∀ a b : V, V.valuation (a - b) < 1 → r a = r b :=
    ⟨e.symm.toRingHom.comp (IsLocalRing.residue V), e.symm_apply_apply, fun a b h => congrArg e.symm (z a b h)⟩
  obtain ⟨-, -, G, q, -, g1, -, -, g2, g3, -⟩ := HigherDimensionalSources.dc K Ω _ F V r ⊥ ⟨fun c => ⟨_, r1 c⟩, fun c => ⟨_, r1 (algebraMap K _ c)⟩, fun y => ⟨by
    rintro ⟨c, rfl⟩; exact ⟨_, F.algebraMap_mem c, r1 (algebraMap K _ c)⟩, by
    rintro ⟨y, m, rfl⟩
    obtain ⟨c, h⟩ := t y m y.2
    exact ⟨c, ((r2 y (i (algebraMap K _ c)) h).trans (r1 _)).symm⟩⟩⟩
  obtain ⟨s, o⟩ := g2 (.ofRingEquiv (f := σ.toRingEquiv) fun ⟨_, c, h⟩ => by subst h; exact σ.commutes c)
  refine ⟨s, (g1 s).1 s.2, fun y => ?_⟩
  have := g3 s (i y) (i (restrictToConstants F s y)) rfl
  rw [r1, r1, o] at this
  exact (congrArg Subtype.val this).symm
end ProPGrothendieck.MarkedLine

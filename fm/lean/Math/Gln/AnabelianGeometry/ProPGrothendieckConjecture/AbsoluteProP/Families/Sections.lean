import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.InvariantRoot
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.RootsOfUnity

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open IntermediateField Polynomial
open ProPGrothendieck.SurfaceActionWeightCriterion (PreservesValuationSubring₃)
theorem transcendental_and_isAlgebraic_coordinate (K : Type) [Field K] : Transcendental K (tt K) ∧ Algebra.IsAlgebraic K⟮tt K⟯ (RatFuncAlgebraicClosure₃ K) := by
  refine ⟨(transcendental_algebraMap_iff (algebraMap (RatFunc K) _).injective).2 RatFunc.transcendental_X, ?_⟩
  have m : ∀ r, algebraMap (RatFunc K) (RatFuncAlgebraicClosure₃ K) r ∈ K⟮tt K⟯ := fun r => by
    have := (IntermediateField.mem_map _ (f := IsScalarTower.toAlgHom K (RatFunc K) (RatFuncAlgebraicClosure₃ K))).2 ⟨r, RatFunc.adjoin_X.ge trivial, rfl⟩
    rwa [adjoin_map, Set.image_singleton] at this
  let _ : Algebra (RatFunc K) K⟮tt K⟯ := ((algebraMap (RatFunc K) (RatFuncAlgebraicClosure₃ K)).codRestrict K⟮tt K⟯ m).toAlgebra
  have : IsScalarTower (RatFunc K) K⟮tt K⟯ (RatFuncAlgebraicClosure₃ K) := .of_algebraMap_eq fun _ => rfl
  exact .tower_top (K := RatFunc K) _
theorem exists_continuous_section_of_subgroup {A E H : Type} [Group A] [TopologicalSpace A] [CompactSpace A] [Group E] [TopologicalSpace E] [Group H] [TopologicalSpace H] [T2Space H] {D : Subgroup A} {G : Subgroup H}
    {j : A →* E} {q : E →* H} (c : IsClosed (D : Set A)) (jc : Continuous j) (qc : Continuous q) (k : ∀ a ∈ D, q (j a) = 1 → j a = 1) (o : ∀ g ∈ G, ∃ a ∈ D, q (j a) = g) :
    ∃ s : G →* E, Continuous s ∧ ∀ a ∈ D, ∀ g : G, q (j a) = g → j a = s g := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 c.isCompact
  have l : G ≤ (q.comp (j.comp D.subtype)).range := fun g m => let ⟨a, d, e⟩ := o g m; ⟨⟨a, d⟩, e⟩
  obtain ⟨s, sc, h⟩ := exists_continuous_factor_of_ker_le₃ (q.comp (j.comp D.subtype)).rangeRestrict (j.comp D.subtype) ((qc.comp (jc.comp continuous_subtype_val)).subtype_mk _) (MonoidHom.rangeRestrict_surjective _)
    (jc.comp continuous_subtype_val) fun a m => k a a.2 (congrArg Subtype.val m)
  exact ⟨s.comp (Subgroup.inclusion l), sc.comp (continuous_subtype_val.subtype_mk _), fun a d g e => (h ⟨a, d⟩).symm.trans (congrArg s (Subtype.ext e))⟩
theorem exists_isPlaceSection_of_placeLiesOver {p : ℕ} [Fact p.Prime] {K Ω E : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group E] [TopologicalSpace E] {t : Ω} (n : Transcendental K t) [Algebra.IsAlgebraic K⟮t⟯ Ω]
    {S : Finset K} {e : K →+* Qb p} {ι : Qb p →+* Ω} {j : (Ω ≃ₐ[K⟮t⟯] Ω) →* E} {q : E →* G0 p} (ov : IsActionOnConstants e ι j q) (jc : Continuous j) (js : Function.Surjective j) (hk : PuncturedLineProPKernel p t (pb S) ≤ j.ker) (x : Qb p) :
    (∃ V, PlaceLiesOver₇ ι K t x V) ∧ ∀ V, ∀ G ≤ EmbeddedFieldGaloisGroup e, x ∉ e '' S → PlaceLiesOver₇ ι K t x V → IsFixedBySubgroup₅ G x → ∃ s : G →* E, IsPlaceSection j q V s ∧ ∀ (a : Ω ≃ₐ[K⟮t⟯] Ω) (g : G), PreservesValuationSubring₃ a V → q (j a) = g → j a = s g := by
  obtain ⟨qc, i1, i2, i3, i4, i5⟩ := ov
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := hs_gal K⟮t⟯
  obtain ⟨ζ, h⟩ := (MarkedLine.rootsOfUnity_holds p Ω).1
  obtain ⟨-, ti, tj⟩ := MarkedLine.kummerCharactersInertiaOnLine_of_padicPowers MarkedLine.padicPowers_holds₄ MarkedLine.rootsOfUnity_holds p K Ω K⟮t⟯ (AdjoinSimple.gen K t) ζ rfl (mt isAlgebraic_iff.1 n) h
  have al : ∀ z, IsAlgebraic K (ι z) := fun z => (i1 _).1 ⟨z, rfl⟩
  obtain ⟨ex, tj⟩ := tj _ (al x)
  refine ⟨ex, fun V G l m ⟨v, w⟩ f => ?_⟩
  let D : Subgroup (Ω ≃ₐ[K⟮t⟯] Ω) := ⟨⟨⟨{s | ∀ y, s y ∈ V ↔ y ∈ V}, fun b c y => (b _).trans (c y)⟩, fun _ => .rfl⟩, fun {s} b y => (b _).symm.trans (by simp)⟩
  have o : ∀ g ∈ G, ∃ a ∈ D, q (j a) = g := fun g m => by
    obtain ⟨y, rfl⟩ := i5.ge (l m)
    obtain ⟨a, rfl⟩ := js y
    obtain ⟨W, b⟩ : ∃ W : ValuationSubring Ω, ∀ z, a z ∈ W ↔ z ∈ V := ⟨V.comap (a.symm : Ω →+* Ω), fun z => by simp⟩
    have u : W.valuation (a (t - ι x)) < 1 := by rwa [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ← map_inv₀, b, ← FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂]
    rw [map_sub, ← i3, f _ m, show a t = t from a.commutes (AdjoinSimple.gen K t)] at u
    obtain ⟨c, d⟩ := (tj W ⟨fun z => v.1 (top_unique fun y _ => (b y).1 (z.ge trivial)), fun z y => by
      rw [← a.apply_symm_apply z, b]
      exact v.2 _ (y.algHom (a.symm.toAlgHom.restrictScalars K))⟩ u).1 V v w
    refine ⟨c * a, fun z => (d _).trans (b z), ?_⟩
    rw [map_mul, map_mul, show q (j c) = 1 from i4.ge ⟨c, c.2, rfl⟩, one_mul]
  have un : (V.comap (algebraMap K⟮t⟯ Ω)).valuation (aeval (AdjoinSimple.gen K t) (pb S)) = 1 := by
    rw [pb, map_prod, map_prod]
    refine Finset.prod_eq_one fun b s => ?_
    have y : V.valuation (ι (x - e b)) = 1 := ((V.valuation_le_one_iff _).2 (v.2 _ (al _))).eq_of_not_lt fun y =>
      m ⟨b, s, (sub_eq_zero.1 ((map_eq_zero ι).1 (MarkedLine.eq_zero_of_isAlgebraic_of_place_valuation_lt_one v (al _) y))).symm⟩
    have z : V.valuation (algebraMap K⟮t⟯ Ω (aeval (AdjoinSimple.gen K t) (X - C b))) = 1 := by
      rw [← y, ← V.valuation.map_add_eq_of_lt_right (w.trans_eq y.symm)]
      simp [i2]
    generalize aeval (AdjoinSimple.gen K t) (X - C b) = r at z
    exact (((V.comap (algebraMap K⟮t⟯ Ω)).valuation_le_one_iff r).2 ((V.valuation_le_one_iff _).1 z.le)).eq_of_not_lt fun y => z.not_lt (by simpa [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] using y)
  obtain ⟨s, sc, k⟩ := exists_continuous_section_of_subgroup (D := D) (Set.ofPred_forall _ ▸ isClosed_iInter fun y => ⟨MarkedLine.isLocallyConstant_algEquiv_apply₃ (A := K⟮t⟯) y {x | x ∈ V ↔ y ∈ V}ᶜ⟩ :) jc qc (fun a d z => by
    have g : a ∈ Ge K⟮t⟯ := (hs_mem _).2 fun y b => by
      obtain ⟨y, rfl⟩ := (i1 y).2 b
      rw [← i3, z]
      rfl
    exact hk ⟨⟨a, g⟩, Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v (not_not.2 un) _ (((ti V v).2 ⟨a, g⟩).1 d), rfl⟩) o
  refine ⟨s, ⟨sc, fun g => ?_⟩, fun a g d => k a d g⟩
  obtain ⟨a, d, z⟩ := o g g.2
  exact ⟨by rw [← k a d g z, z], a, d, k a d g z⟩
theorem placeSectionsExist_of (pg : NormalClosedSubgroupCover) : PlaceSectionsExist := by
  intro p _ k _ _ _ S e ι q o _ ov
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨n, a⟩ := transcendental_and_isAlgebraic_coordinate k
  have := (pg p k (RatFuncAlgebraicClosure₃ k) (tt k) S o ⟨e.toRingHom⟩ n a (pb S) (monic_prod_X_sub_C _ _).ne_zero).1
  exact exists_isPlaceSection_of_placeLiesOver n ov QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective _) (by rw [QuotientGroup.ker_mk', Subgroup.normalCore_eq_self])
end ProPGrothendieck.ForallProSigmaSurfaceQuotients

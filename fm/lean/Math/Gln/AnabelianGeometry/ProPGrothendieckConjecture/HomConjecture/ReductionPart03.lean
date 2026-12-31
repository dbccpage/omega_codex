import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.ElementaryQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Homomorphisms.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.CurveOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField

theorem exists_finite_places_integral_outside {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) (cv : Cv L ∅)
    (A : Finset Ω) (hA : (A : Set Ω) ⊆ L) : ∃ C : Set (ValuationSubring L), C.Finite ∧
      ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C → (A : Set Ω) ⊆ V := by
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨⟨n, hn⟩, ha, -⟩ := geometricGroup_comparison 2 K Ω L ∅ cv
  obtain ⟨_, _, _, -⟩ := hn
  refine ⟨(fun P : Place (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) => P.1.comap (CurvesBelowTowersStatements.geometricFunctionFieldInclusion L)) '' ⋃ a : A, {P | FunctionFieldAdelesRiemannRoch.ord P (CurvesBelowTowersStatements.geometricFunctionFieldInclusion L ⟨a, hA a.2⟩) ≠ 0},
    (Set.finite_iUnion fun a => FunctionFieldAdelesRiemannRoch.ord_finite _).image _, fun V v h a m => by_contra fun c => h ?_⟩
  obtain ⟨P, hP⟩ := (exists_place_comap_eq_iff (k := algebraicClosure K Ω) (M := CurvesBelowTowersStatements.GeometricFunctionField L) V).2 ⟨fun x => v.2 _ (mem_algebraicClosure_iff.1 x.2), v.1⟩
  refine ⟨P, Set.mem_iUnion.2 ⟨⟨a, m⟩, fun e => c ?_⟩, by simp only [← hP]; rfl⟩
  exact (hP.ge ((FunctionFieldAdelesRiemannRoch.mem_iff_ord P _).2 e.ge) :)

theorem map_Ge_proP_big_infinite (hb : allHomConjectureGroupProperty) {p : ℕ} [Fact p.Prime] {K Ω' E : Type} [Field K] [CharZero K] [Field Ω'] [IsAlgClosed Ω'] [Algebra K Ω'] [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {L' : IntermediateField K Ω'} {C' : Set (ValuationSubring L')}
    {j : (Ω' ≃ₐ[L'] Ω') →* E} (sp : IsSubPadic p K) (cv : Cv L' C') (jc : Continuous j) (jk : j.ker = (MaxProPUnramifiedKernel L' C' p).map (Ge L').subtype)
    (ab : ∃ x ∈ Ge L', ∃ y ∈ Ge L', j (x * y) ≠ j (y * x)) :
    CompactSpace ((Ge L').map j) ∧ TotallyDisconnectedSpace ((Ge L').map j) ∧ ProP p ((Ge L').map j) ∧ Big p ((Ge L').map j) ∧
      Infinite ((Ge L').map j) := by
  have : CharZero (algebraicClosure K Ω') := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω') := IsAlgClosure.isAlgClosed K
  have jn : ∀ s : Ge L', j s.1 = 1 ↔ s ∈ MaxProPUnramifiedKernel L' C' p := fun s => by
    rw [← MonoidHom.mem_ker, jk]
    exact Subgroup.mem_map_iff_mem (Ge L').subtype_injective
  have q := qt_hmH_of_trivial_on_Nu p C' j jc fun s hs => (jn s).2 hs
  obtain ⟨h1, h2, h3⟩ := (prp_holds p K Ω' L' C' cv).2 _ _ q
  refine ⟨h1, h2, h3, (hb p _ K Ω' L' C' _ cv q).2.2 (emb p _ K sp).1 (Subgroup.ext fun s => ?_) ?_⟩
  · rw [← jn, MonoidHom.mem_ker, Subtype.ext_iff]; rfl
  · obtain ⟨x, hx, y, hy, h⟩ := ab
    refine ⟨hmH j ⟨x, hx⟩, hmH j ⟨y, hy⟩, fun h' => h ?_⟩
    rw [map_mul, map_mul]; exact congrArg Subtype.val h'

theorem geometricImageTrivialOrOpen_of_groupProperty (hb : allHomConjectureGroupProperty) : GeometricImageTrivialOrOpen := by
  classical
  intro p _ K K1 Ω Ω' E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L L' C' A e φ j t h cv
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  have := cv.2.2.2.1
  obtain ⟨_, _, hP, hB, -⟩ := map_Ge_proP_big_infinite hb t.sp t.cv t.jc t.jk t.nab
  have le : (Ge L).map φ ≤ (Ge L').map j := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨u, hu⟩ := t.js (φ s)
    refine ⟨u, (hm_mem u).2 fun x hx => ?_, hu⟩
    have h1 := h.cmp s u hu.symm ⟨x, mem_algebraicClosure_iff.2 hx⟩ ⟨u x, mem_algebraicClosure_iff.2 (isAlgebraic_algEquiv_apply₂ u hx)⟩ rfl
    rw [(hm_mem s).1 hs _ (((Algebra.IsAlgebraic.isAlgebraic _).algHom e).tower_top K1)] at h1
    exact congrArg Subtype.val (e.toRingHom.injective h1)
  obtain ⟨C, hC, hV⟩ := exists_finite_places_integral_outside L cv A fun a m => by
    obtain ⟨y, rfl⟩ := h.gen.ge (subset_adjoin K _ m)
    exact y.2
  have cv1 : Cv L C := ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, hC⟩
  let r : Ge L →* (Ge L').map j := (Subgroup.inclusion le).comp (hmH φ)
  have rc : Continuous r := (h.pc.comp continuous_subtype_val).subtype_mk _
  have hn : ∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1 := fun s hs => by
    suffices r s = 1 from congrArg Subtype.val this
    by_contra hne
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := r s)) (Ne.symm hne)
    obtain ⟨n, he⟩ := hP U.toSubgroup U.isOpen inferInstance
    refine hU (Subgroup.mem_sInf.1 hs (U.toSubgroup.comap r) ⟨inferInstance, U.isOpen.preimage rc, exists_eq_pow_of_dvd_prime_pow (e := n) Fact.out ?_,
      fun V v c u m => ?_⟩) rfl
    · rw [Subgroup.index_comap, ← he]; exact Subgroup.relIndex_dvd_index_of_normal _ _
    · have : r u = 1 := Subtype.ext (h.unr V (fun c => v.2 _ ((isAlgebraic_algebraMap c).tower_top K1)) (hV V v c) u m)
      rw [Subgroup.mem_comap, this]; exact one_mem _
  refine ⟨⟨C, cv1, hn⟩, ?_⟩
  have q := qt_hmH_of_trivial_on_Nu p C φ h.pc hn
  obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt L q
  obtain ⟨-, ⟨s, hs⟩, -⟩ := hb p _ K1 Ω L C _ cv1 q
  have ic : Continuous (Subgroup.inclusion le) := continuous_subtype_val.subtype_mk _
  refine (elementaryQuotient_main t.odd hP hB (φ.range.subgroupOf _) (((Ge L).map φ).subgroupOf _) (s.image (Subgroup.inclusion le))
    (h.po.preimage continuous_subtype_val) (fun x ⟨u, _, m⟩ => ⟨u, m⟩) ?_ ?_).imp (fun b u hu => ?_) id
  · rintro d ⟨u, hu⟩ y ⟨x, hx, m⟩
    refine ⟨u * x * u⁻¹, normal_geometricGroup.conj_mem x hx u, ?_⟩
    rw [map_mul, map_mul, map_inv, hu, m]; rfl
  · apply SetLike.coe_injective
    rw [Finset.coe_image, ← MonoidHom.map_closure, Subgroup.topologicalClosure_coe, Subgroup.coe_map,
      ic.isClosedMap.closure_image_eq_of_continuous ic, ← Subgroup.topologicalClosure_coe, hs, ← Subgroup.inclusion_range le,
      MonoidHom.coe_range, Subgroup.coe_top, Set.image_univ]
  · have : r ⟨u, hu⟩ ∈ (⊥ : Subgroup _) := b ▸ ⟨u, hu, rfl⟩
    exact congrArg Subtype.val (Subgroup.mem_bot.1 this)
end ProPGrothendieck

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ExampleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck
open IntermediateField
theorem exists_extensionGroup_of_quotient {G G' Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Group G'] [TopologicalSpace G'] [Group Q] [TopologicalSpace Q] [T2Space Q] (H : Subgroup G) (hn : H.Normal)
    (hc : IsClosed (H : Set G)) (h : H →* Q) (h1 : Continuous h) (h2 : Function.Surjective h) (hN : (h.ker.map H.subtype).Normal)
    (r : G' →* G) (r1 : Continuous r) (r2 : IsOpen (r.range : Set G)) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : T2Space E) (j : Q →* E) (φ : G' →* E),
      Continuous j ∧ Function.Injective j ∧ j.range.Normal ∧ Continuous φ ∧ j.range ⊔ φ.range = ⊤ ∧ j.range.comap φ = H.comap r ∧
      IsOpen (φ.range : Set E) ∧ (∀ s, ∀ t ∈ h.ker, r s = t.1 → φ s = 1) ∧
      ∀ (s : G') (c : Q → Q), (∀ x, j (c x) = φ s * j x * (φ s)⁻¹) → ∀ x y : H, y.1 = r s * x.1 * (r s)⁻¹ → h y = c (h x) := by
  let N := h.ker.map H.subtype
  have : CompactSpace H := isCompact_iff_compactSpace.1 hc.isCompact
  have : IsClosed (N : Set G) := hc.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage h1)
  let π := QuotientGroup.mk' N
  have hπ : ∀ x, π x = 1 ↔ x ∈ N := fun x => QuotientGroup.eq_one_iff x
  have πc : Continuous π := QuotientGroup.continuous_mk
  let j0 : Q →* G ⧸ N := h.liftOfSurjective h2 ⟨π.comp H.subtype, fun x hx => (hπ _).2 ⟨x, hx, rfl⟩⟩
  have hj : ∀ x, j0 (h x) = π x.1 := fun x => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  have jc : Continuous j0 := (h1.isClosedMap.isQuotientMap h1 h2).continuous_iff.2 (by
    rw [show j0 ∘ h = π ∘ Subtype.val from funext hj]; exact πc.comp continuous_subtype_val)
  have ji : Function.Injective j0 := (injective_iff_map_eq_one _).2 fun q hq => by
    obtain ⟨x, rfl⟩ := h2 q
    obtain ⟨y, hy, e⟩ := (hπ _).1 ((hj x).symm.trans hq)
    obtain rfl : y = x := Subtype.ext e
    exact hy
  have jr : j0.range = H.map π := le_antisymm
    (by rintro _ ⟨q, rfl⟩; obtain ⟨x, rfl⟩ := h2 q; exact ⟨x.1, x.2, (hj x).symm⟩) (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hj ⟨x, hx⟩⟩)
  let E : Subgroup (G ⧸ N) := j0.range ⊔ (π.comp r).range
  let j : Q →* E := j0.codRestrict E fun x => Subgroup.mem_sup_left ⟨x, rfl⟩
  let φ : G' →* E := (π.comp r).codRestrict E fun x => Subgroup.mem_sup_right ⟨x, rfl⟩
  have e1 : j.range = j0.range.subgroupOf E := Subgroup.ext fun z =>
    ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have e2 : φ.range = (π.comp r).range.subgroupOf E := Subgroup.ext fun z =>
    ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, j, φ, jc.subtype_mk _,
    fun x y e => ji (congrArg Subtype.val e), ?_, (πc.comp r1).subtype_mk _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, jr]; exact (hn.map π (QuotientGroup.mk'_surjective N)).subgroupOf E
  · rw [e1, e2, ← Subgroup.subgroupOf_sup le_sup_left le_sup_right, Subgroup.subgroupOf_self]
  · rw [e1, jr]
    ext s
    refine ⟨fun ⟨x, hx, e⟩ => ?_, fun hs => ⟨r s, hs, rfl⟩⟩
    obtain ⟨y, -, hy⟩ : x⁻¹ * r s ∈ N := QuotientGroup.eq.1 e
    exact (H.mul_mem_cancel_left (H.inv_mem hx)).1 (hy ▸ y.2)
  · rw [e2, MonoidHom.range_comp]
    exact (QuotientGroup.isOpenMap_coe _ r2).preimage continuous_subtype_val
  · exact fun s t ht e => Subtype.ext ((hπ _).2 ⟨t, ht, e.symm⟩)
  · intro s c hs x y e
    refine ji (Eq.trans ?_ (congrArg Subtype.val (hs (h x))).symm)
    show _ = π (r s) * j0 (h x) * (π (r s))⁻¹
    rw [hj, hj, e, map_mul, map_mul, map_inv]
theorem exists_index_openSubgroup_eq_pow_of_proP {p : ℕ} (hp : p.Prime) {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
    (hQ : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q) (U : OpenSubgroup Q) : ∃ e, U.toSubgroup.index = p ^ e := by
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨e, he⟩ := hQ U.toSubgroup.normalCore
    (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.toSubgroup.normalCore_isClosed U.isClosed)) inferInstance
  exact exists_eq_pow_of_dvd_prime_pow hp (he ▸ Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le)
section
variable {K K' Ω : Type} [Field K] [Field K'] [Field Ω] [Algebra K Ω] [Algebra K' Ω] {L : IntermediateField K Ω} {L' : IntermediateField K' Ω}
theorem maxProPUnramifiedKernel_le_comap {p : ℕ} (hp : p.Prime) (hK : ∀ x : Ω, IsAlgebraic K' x ↔ IsAlgebraic K x) (r : Ge L' →* Ge L) (hc : Continuous r)
    (hr : ∀ s x, (r s).1 x = s.1 x) : MaxProPUnramifiedKernel L' ∅ p ≤ (MaxProPUnramifiedKernel L ∅ p).comap r := fun s hs => by
  refine Subgroup.mem_sInf.2 fun U ⟨h1, h2, ⟨e, he⟩, h4⟩ => ?_
  refine Subgroup.mem_sInf.1 hs (U.comap r) ⟨h1.comap r, h2.preimage hc, exists_eq_pow_of_dvd_prime_pow (e := e) hp ?_, fun V hV _ t ht =>
    h4 V ⟨hV.1, fun x hx => hV.2 x ((hK x).2 hx)⟩ (Set.notMem_empty _) (r t) fun x hx => by rw [hr]; exact ht x hx⟩
  rw [Subgroup.index_comap, ← he]
  exact Subgroup.relIndex_dvd_index_of_normal U _
theorem exists_continuous_galois_hom_toRingEquiv_eq [Algebra.IsAlgebraic L Ω] [Algebra.IsAlgebraic L' Ω] (hL : ∀ x ∈ L, x ∈ L') :
    ∃ r : (Ω ≃ₐ[L'] Ω) →* (Ω ≃ₐ[L] Ω), Continuous r ∧ ∀ s, (r s).toRingEquiv = s.toRingEquiv := by
  let r : (Ω ≃ₐ[L'] Ω) →* (Ω ≃ₐ[L] Ω) := MonoidHom.mk'
    (fun s => { s.toRingEquiv with commutes' := fun c => s.commutes ⟨c.1, hL _ c.2⟩ }) fun _ _ => rfl
  refine ⟨r, continuous_of_continuousAt_one r fun W hW => ?_, fun _ => rfl⟩
  rw [map_one] at hW
  obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset W).1 hW
  exact (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun t ht => hS _ ht⟩
end
theorem exists_finite_constantExtension_curve_containing {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} {C}
    (hL : Cv L C) (B : Finset Ω) : ∃ (K' : IntermediateField K Ω) (L' : IntermediateField K' Ω) (r : (Ω ≃ₐ[L'] Ω) →* (Ω ≃ₐ[L] Ω)),
    FiniteDimensional K K' ∧ Cv L' ∅ ∧ Continuous r ∧ IsOpen (r.range : Set (Ω ≃ₐ[L] Ω)) ∧ (∀ s, (r s).toRingEquiv = s.toRingEquiv) ∧
    ∀ x ∈ B, x ∈ L' := by
  classical
  obtain ⟨⟨t, ht⟩, hd, -, ha, -⟩ := hL
  have h1 : Algebra.trdeg K Ω = 1 := by rw [← trdeg_add_eq K L (A := Ω), hd, trdeg_eq_zero, add_zero]
  obtain ⟨K', hf, hb⟩ := exists_finiteDimensional_algebraicClosure_adjoin_eq_bot h1 (t ∪ B)
  have h2 : Algebra.trdeg K' Ω = 1 := by rw [← h1, ← trdeg_add_eq K K' (A := Ω), trdeg_eq_zero (R := K) (A := K'), zero_add]
  have hle : ∀ x ∈ L, x ∈ adjoin K' ((t ∪ B : Finset Ω) : Set Ω) := fun x hx =>
    (show adjoin K (t : Set Ω) ≤ (adjoin K' ((t ∪ B : Finset Ω) : Set Ω)).restrictScalars K from
      adjoin_le_iff.2 fun y hy => subset_adjoin K' _ (Finset.mem_union_left _ hy)) (ht ▸ hx)
  obtain ⟨u, hu⟩ := (trdeg_ne_zero_iff.1 (hd ▸ one_ne_zero : Algebra.trdeg K L ≠ 0)).transcendental
  obtain ⟨h3, h4⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 _ (hle u.1 u.2) fun h => hu (IntermediateField.isAlgebraic_iff.2 (h.restrictScalars K))
  obtain ⟨r, rc, hr⟩ := exists_continuous_galois_hom_toRingEquiv_eq hle
  obtain ⟨c, hc⟩ := intermediateField_fg_of_finiteDimensional K'
  refine ⟨K', _, r, hf, ⟨⟨_, rfl⟩, h3, hb, h4, Set.finite_empty⟩, rc, Subgroup.isOpen_of_mem_nhds _ (g := 1)
    ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨c ∪ (t ∪ B), fun σ hσ => ?_⟩), hr, fun x hx => subset_adjoin K' _ (Finset.mem_union_right _ hx)⟩
  have k1 := ringEquiv_fixes_adjoin_of_fixes_generators (F := K) σ.toRingEquiv c (fun z => σ.commutes (algebraMap K L z)) fun x hx => hσ x (Finset.mem_union_left _ hx)
  rw [hc] at k1
  have k2 := ringEquiv_fixes_adjoin_of_fixes_generators (F := K') σ.toRingEquiv ((t ∪ B : Finset Ω) : Set Ω) (fun z => k1 z.1 z.2) fun x hx => hσ x (Finset.mem_union_right _ hx)
  exact ⟨{ σ.toRingEquiv with commutes' := fun z => k2 z.1 z.2 }, AlgEquiv.ext fun x => DFunLike.congr_fun (hr _) x⟩
end ProPGrothendieck

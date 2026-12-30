import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.CountingHomomorphisms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurvesBelowTowersStatements
theorem nonempty_ringHom_of_isAlgClosed (F k Ω : Type) [Field F] [Field k] [Field Ω] [Algebra F k] [Algebra F Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic F k] : Nonempty (k →+* Ω) :=
  ⟨(IsAlgClosed.lift : k →ₐ[F] Ω)⟩
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {C : Set (ValuationSubring L)} [Algebra.IsAlgebraic L Ω]
  [CharZero K] [IsAlgClosed Ω] {S : Finset (Place (algebraicClosure K Ω) (GeometricFunctionField L))} (hS : ∀ V, V ∈ S ↔ V.1.comap (geometricFunctionFieldInclusion L) ∈ C)
include hS
omit [CharZero K] in
theorem exists_isFreeBasisUnramifiedOutside [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] (d : Algebra.trdeg K L = 1)
    {p : ℕ} [Fact p.Prime] (ι : algebraicClosure K Ω →+* PadicAlgCl p) {n r : ℕ} (hn : IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField L) n) (h0 : S.Nonempty) (hr : 2 * n + S.card = r + 1) :
    ∃ z : Fin r → ProPGrothendieck.Ge L, isFreeBasisUnramifiedOutside L C z := by
  have := isAlgebraic_constant_extension (L := L)
  have : CharZero (GeometricFunctionField L) := algebraRat.charZero _
  obtain ⟨_, _⟩ := isGalois_and_compactSpace_of_isAlgClosed (GeometricFunctionField L) Ω
  have hin : ∀ V, IsPlaceTrivialOnConstants K V → ∀ s : Ge L, (∀ z, z ∈ V ↔ s.1 z ∈ V) ↔ CurveFamilyReduction.Ine s.1 V := fun V v s =>
    mem_iff_map_mem_iff_valuation_sub_lt_one (k := algebraicClosure K Ω) V s.1.toRingEquiv (geometricGroup_fixes_algebraicClosure L s) (isRationalPlace_algebraicClosure L d v).hr
  let ψ := geometricGroupEquiv L
  have hc : Continuous ψ := continuous_induced_rng.2 (continuous_galois_monoidHom_of_apply_eq ((Ge L).subtype.comp ψ.toMonoidHom) fun _ _ => rfl)
  have hc' : Continuous ψ.symm := (hc.homeoOfEquivCompactToT2 (f := ψ.toEquiv)).symm.continuous
  obtain ⟨E, _, _, _, π, α, p1, p2, p3, p4, p5⟩ := ProSigmaFreeGroups.exists_free_quotient_unramified_off (Ω := Ω) ⟨ι⟩ hn S h0 hr
  choose z hz using fun i => p2 (α i)
  refine ⟨ψ ∘ z, fun T _ _ a => ?_⟩
  obtain ⟨t, ⟨t1, t2⟩, tu⟩ := p3 T (fun _ _ _ => trivial) a
  refine ⟨(t.comp π).comp ψ.symm.toMonoidHom, ⟨⟨((t1.comp_continuous p1).isOpen_fiber 1).preimage hc', fun V v c s i =>
    (congrArg t (p5 (placeBelowValuationSubring L v) V _ (fun h => c ((hS _).1 h)) ⟨rfl, (hin V v s).2 i⟩)).trans t.map_one⟩, funext fun i => by simp [hz, ← t2]⟩, fun s ⟨⟨s1, s2⟩, s3⟩ => ?_⟩
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  obtain ⟨q, q1, q2⟩ := CurveSurfaceGroup.as_lift π (s.comp ψ.toMonoidHom) p1 p2 (continuous_of_continuousAt_one _ (by
    rw [ContinuousAt, map_one, nhds_discrete T, Filter.tendsto_pure]; exact (s1.preimage hc).mem_nhds (map_one (s.comp ψ.toMonoidHom)))) fun δ h =>
    p4 δ h (s.comp ψ.toMonoidHom).ker inferInstance (s1.preimage hc) fun P V δ h i => s2 V (pl_of_comap_eq_place i.1) (fun c => h ((hS _).2 (i.1 ▸ c))) _ ((hin V (pl_of_comap_eq_place i.1) _).1 i.2)
  rw [← tu q ⟨(IsLocallyConstant.iff_continuous _).2 q1, funext fun i => by simp [← hz, q2, ← s3]⟩]
  exact MonoidHom.ext fun δ => by simp [q2]
theorem Cn_iff_le_card {n : ℕ} : Cn' L C n ↔ n ≤ S.card := by
  refine ⟨fun ⟨W, w⟩ => ?_, fun h => ?_⟩
  · simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (fun i => placeBelowValuationSubring L (w i).1) (fun i _ => (hS _).2 (w i).2.1) fun i _ j _ e =>
      let ⟨g, h⟩ := exists_conj_of_placeBelow_eq L _ _ e; ((w j).2.2 i g.1 g.2 (SetLike.ext h)).symm
  · have := isAlgebraic_constant_extension (L := L)
    choose O o using fun P : Place (algebraicClosure K Ω) (GeometricFunctionField L) => ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := Ω) P.1
    refine ⟨fun i => O (S.equivFin.symm (i.castLE h)), fun i => ⟨pl_of_comap_eq_place (o _), ?_, fun j u m e => ?_⟩⟩
    · have := (hS _).1 (S.equivFin.symm (i.castLE h)).2
      rwa [← o] at this
    · refine Fin.castLE_injective h (S.equivFin.symm.injective (Subtype.ext (Subtype.ext ?_)))
      rw [← o, ← o, ← show _ = O _ from e]
      exact SetLike.ext fun z : GeometricFunctionField L => iff_of_eq (congrArg (· ∈ O (S.equivFin.symm (i.castLE h))) (geometricGroup_apply_eq_of_mem_constantExtension L ⟨u, m⟩ z z.2).symm)
end
variable {K Ω Ω' : Type} [Field K] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra Ω Ω'] {L : IntermediateField K Ω} {C : Set (ValuationSubring L)}
  {F : IntermediateField K Ω} {J : Ω →+* Ω'} {M : IntermediateField F Ω'} {D : Set (ValuationSubring M)} {V : ValuationSubring Ω}
  [Algebra.IsAlgebraic L Ω] [IsAlgClosed Ω] [CharZero K] [IsAlgClosed Ω']
theorem exists_isFreeBasisUnramifiedOutside_rank_le {p : ℕ} [Fact p.Prime] (ι : Ω →+* PadicAlgCl p) (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) (h : IsGenericPuncture L C F J M D) (fM : M.FG) (cM : ∀ n, Cn' L C n → Cn' M D (n + 1)) (v : IsPlaceTrivialOnConstants K V)
    (one : ∀ W, IsPlaceTrivialOnConstants K W → W.comap (algebraMap L Ω) = V.comap (algebraMap L Ω) → ∃ g ∈ ProPGrothendieck.Ge L, ∀ x, g x ∈ W ↔ x ∈ V) :
    ∃ (l m : ℕ) (z : Fin l → ProPGrothendieck.Ge L) (y : Fin m → ProPGrothendieck.Ge M), l ≤ m ∧ isFreeBasisUnramifiedOutside L (insert (V.comap (algebraMap L Ω)) C) z ∧ isFreeBasisUnramifiedOutside M D y := by
  classical
  let k := algebraicClosure K Ω
  let k' := algebraicClosure F Ω'
  have := h.2.2.2.2.1
  have := hs_alg h.1
  have := isAlgebraic_constant_extension (L := L)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap F _).injective
  have : IsAlgClosed k' := IsAlgClosure.isAlgClosed F
  let ι' : k →+* k' := (J.comp (algebraMap k Ω)).codRestrict k' fun z => mem_algebraicClosure_iff.2 ((isAlgebraic_iff_mem_range_algebraMap h.1 _).2 ⟨_, (h.2.1 _ (mem_algebraicClosure_iff.1 z.2)).symm⟩)
  obtain ⟨n, hn, fin⟩ := exists_genus_and_finite_places_above L d f
  obtain ⟨-, -, fin'⟩ := exists_genus_and_finite_places_above M h.2.2.2.1 fM
  obtain ⟨-, x, xL, ht⟩ := isGenericPuncture_trdeg_and_transcendental h
  have h1 := trdeg_algebraicClosure_eq_one d
  rw [trdeg_eq_of_isAlgebraic_intermediateField (GeometricFunctionField L)] at h1
  have ha := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one h1 (geometricFunctionFieldInclusion L ⟨x, xL⟩) fun o => ht (h.2.1 x ((IntermediateField.isAlgebraic_iff.1 o).restrictScalars K) ▸ isAlgebraic_algebraMap _)
  obtain ⟨j, cx, -⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental ι' (J.comp (algebraMap (GeometricFunctionField L) Ω)) (fun _ => rfl) (GeometricFunctionField M) (le_antisymm (by
      have v : M ≤ (adjoin k' (Set.range (J.comp (algebraMap (GeometricFunctionField L) Ω)))).restrictScalars F := h.2.2.1.trans_le (adjoin_le_iff.2 (by
        rintro _ ⟨y, hy, rfl⟩
        exact subset_adjoin k' _ ⟨geometricFunctionFieldInclusion L ⟨y, hy⟩, rfl⟩))
      exact adjoin_le_iff.2 v) (adjoin_le_iff.2 (by
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      exact (adjoin_le_iff (T := ((GeometricFunctionField M).toSubfield.comap J).toIntermediateField fun a => (GeometricFunctionField M).algebraMap_mem (ι' a))).2
        (fun y hy => subset_adjoin k' _ (h.2.2.1.ge (subset_adjoin _ _ ⟨y, hy, rfl⟩))) hy))) (geometricFunctionFieldInclusion L ⟨x, xL⟩) ha
    ((ht.restrictScalars (algebraMap F Ω).injective).extendScalars k')
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place k (GeometricFunctionField L)), ∀ P, P ∈ S ↔ P.1.comap (geometricFunctionFieldInclusion L) ∈ C := ⟨_, fun _ => (fin C c).mem_toFinset⟩
  obtain ⟨S', hS'⟩ : ∃ S : Finset (Place k' (GeometricFunctionField M)), ∀ P, P ∈ S ↔ P.1.comap (geometricFunctionFieldInclusion M) ∈ D := ⟨_, fun _ => (fin' D h.2.2.2.2.2.1).mem_toFinset⟩
  have le := (Cn_iff_le_card hS').1 (cM _ ((Cn_iff_le_card hS).2 le_rfl))
  have l2 := Finset.card_insert_le (placeBelowValuationSubring L v) S
  have l3 := (Finset.insert_nonempty (placeBelowValuationSubring L v) S).card_pos
  obtain ⟨z, hz⟩ := exists_isFreeBasisUnramifiedOutside (C := insert (V.comap (algebraMap L Ω)) C) (S := insert (placeBelowValuationSubring L v) S) (r := 2 * n + (insert (placeBelowValuationSubring L v) S).card - 1) (fun P => Finset.mem_insert.trans (or_congr ⟨fun e => e ▸ rfl, fun e => by
    obtain ⟨W, o⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := Ω) P.1
    obtain ⟨g, m, q⟩ := one W (pl_of_comap_eq_place o) (by rw [← e, ← o]; rfl)
    exact Subtype.ext (o.symm.trans (SetLike.ext fun z : GeometricFunctionField L => (iff_of_eq (congrArg (· ∈ W) (geometricGroup_apply_eq_of_mem_constantExtension L ⟨g, m⟩ z z.2).symm)).trans (q _)))⟩ (hS P)))
    d (ι.comp (algebraMap k Ω)) hn (Finset.insert_nonempty ..) (by omega)
  obtain ⟨y, hy⟩ := exists_isFreeBasisUnramifiedOutside (r := 2 * n + S'.card - 1) hS' h.2.2.2.1 (ι.comp (nonempty_ringHom_of_isAlgClosed F k' Ω).some) (constantExtension_genus k k' ι' _ _ j cx n hn) (Finset.card_pos.1 (by omega)) (by omega)
  exact ⟨_, _, z, y, by omega, hz, hy⟩
end ProPGrothendieck.HyperbolicCurves

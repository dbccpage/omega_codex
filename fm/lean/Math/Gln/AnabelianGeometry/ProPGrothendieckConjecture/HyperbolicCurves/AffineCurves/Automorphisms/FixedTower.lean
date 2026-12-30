import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.CommutingAutomorphisms.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.SenTheoryCharts
variable {p : ℕ} [Fact p.Prime] {K Ω Q : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q]
  {M L : IntermediateField K Ω} {C : Set (ValuationSubring M)} {k : ProPGrothendieck.Ge M →* Q}
theorem exists_field_of_open_subgroup (v : Cv M C) (U : Subgroup (ProPGrothendieck.Ge M)) (o : IsOpen (U : Set (ProPGrothendieck.Ge M))) :
    ∃ L, M ≤ L ∧ Cv L ∅ ∧ ∀ u : ProPGrothendieck.Ge M, u ∈ U ↔ ∀ z ∈ L, u.1 z = z := by
  have := v.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  let W : ClosedSubgroup (Ω ≃ₐ[M] Ω) := ⟨U.comap ((MonoidHom.id _).codRestrict _ AbsoluteGenusZero.algEquiv_mem_geometricGroup), (U.isClosed_of_isOpen o).preimage (continuous_id.subtype_mk AbsoluteGenusZero.algEquiv_mem_geometricGroup)⟩
  have e : ∀ u : ProPGrothendieck.Ge M, u ∈ U ↔ ∀ z ∈ (fixedField W.1).restrictScalars K, u.1 z = z := fun u =>
    (SetLike.ext_iff.1 (InfiniteGalois.fixingSubgroup_fixedField W) u.1).symm.trans (mem_fixingSubgroup_iff _ _)
  have l : M ≤ (fixedField W.1).restrictScalars K := fun x m => (fixedField W.1).algebraMap_mem ⟨x, m⟩
  exact ⟨_, l, AbsoluteGenusZero.cv_of_isOpen_fixing v l (by convert o using 1; exact Set.ext fun u => (e u).symm), e⟩
omit [CharZero K] [IsAlgClosed Ω] in
theorem finite_covering_onto_ramified_quotient (G : GaloisHomCondition p C k) (l : M ≤ L) (j : ProPGrothendieck.Ge L →* ProPGrothendieck.Ge M) (jc : Continuous j) (hj : ∀ t x, (j t).1 x = t.1 x) :
    IsStableUnramifiedProPQuotient L {W | W.comap (inclusion l : M →+* L) ∈ C} p (k.comp j).rangeRestrict := by
  have c : Continuous (k.comp j) := G.2.1.comp jc
  refine ⟨c.subtype_mk _, MonoidHom.rangeRestrict_surjective _, fun a ha => ?_, Subgroup.Normal.map inferInstance _ fun s => ⟨⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup s⟩, rfl⟩⟩
  rw [MonoidHom.ker_rangeRestrict]
  change j a ∈ k.ker
  rw [G.2.2.2]
  refine Subgroup.mem_sInf.2 fun N ⟨n, o, ⟨i, hi⟩, u⟩ => Subgroup.mem_sInf.1 ha (N.comap j) ⟨inferInstance, o.preimage jc, ?_, fun W v m s hs => ?_⟩
  · rw [Subgroup.index_comap]
    exact exists_eq_pow_of_dvd_prime_pow Fact.out (hi ▸ Subgroup.relIndex_dvd_index_of_normal _ _)
  · exact u W v m (j s) fun x m => by rw [hj]; exact hs x m
omit [CharZero K] [IsAlgClosed Ω] in
theorem key_exists_tower_hom_of_fixed_closure_map [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] {D : Type} [Group D] [TopologicalSpace D]
    {h : ProPGrothendieck.Ge L →* D} (hs : Function.Surjective h) (r : D →* Q) {T1 e1 T e} (R1 : Rep M k T1 e1) (R : Rep L h T e) (η : Ω ≃ₐ[K] Ω)
    (H : ∀ v : ProPGrothendieck.Ge L, ∃ w : ProPGrothendieck.Ge M, (∀ x, v.1 (η x) = η (w.1 x)) ∧ k w = r (h v)) :
    ∃ ψ : T1.KK →ₐ[algebraicClosure K Ω] T.KK, (∀ y, e (ψ y) = η (e1 y)) ∧ ∀ d y, ψ (T1.af (r d) y) = T.af d (ψ y) := by
  have a : ∀ (v : ProPGrothendieck.Ge L) y, v.1 (η (e1 y)) = η (e1 (T1.af (r (h v)) y)) := fun v y => by
    obtain ⟨w, w1, w2⟩ := H v
    rw [← w2, R1.2, ← w1]
  obtain ⟨η', hη⟩ : ∃ η' : Ω →ₐ[algebraicClosure K Ω] Ω, ∀ x, η' x = η x := ⟨⟨η.toRingEquiv.toRingHom, fun c => by
    obtain ⟨b, e⟩ := (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K Ω)).le c.2
    change η c.1 = c.1
    rw [← e]; exact η.commutes b⟩, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_algHom_lift_of_forall_mem_range e (η'.comp e1) fun y => (R.1 _).2 fun v m => by
    rw [AlgHom.comp_apply, hη, a, MonoidHom.mem_ker.1 m, map_one, map_one]
    rfl
  replace hψ : ∀ y, e (ψ y) = η (e1 y) := fun y => (hψ y).trans (hη _)
  have ie : Function.Injective e := e.toRingHom.injective
  refine ⟨ψ, hψ, fun d y => ie ?_⟩
  obtain ⟨v, rfl⟩ := hs d
  rw [R.2, hψ, hψ, a]
theorem fixes_tower_of_commutes_open_subgroup [IsTopologicalGroup Q] [T2Space Q] (hp : p ≠ 2) (ι : K →+* Qb p) (G : GaloisHomCondition p C k) (ab : ∃ a b : Q, a * b ≠ b * a) (φ : Ω ≃ₐ[K] Ω) (U : Subgroup (ProPGrothendieck.Ge M))
    (o : IsOpen (U : Set (ProPGrothendieck.Ge M))) (H : ∀ u ∈ U, ∃ w : ProPGrothendieck.Ge M, (∀ x, u.1 (φ x) = φ (w.1 x)) ∧ k w = k u) (z : Ω) (hz : ∀ u ∈ k.ker, u.1 z = z) : φ z = z := by
  have := G.1.2.2.2.1
  have := compactSpace_Ge M
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have hι : Nonempty (algebraicClosure K Ω →+* Qb p) := ⟨ι.comp (IsAlgClosed.lift : _ →ₐ[K] K).toRingHom⟩
  obtain ⟨L, l, c, hL⟩ := exists_field_of_open_subgroup G.1 U o
  have := c.2.2.2.1
  obtain ⟨j, jc, hj, js⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup l
  have q := finite_covering_onto_ramified_quotient G l j jc hj
  have q0 : IsStableUnramifiedProPQuotient M C p k := ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M C p⟩
  obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt L q
  obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt M q0
  have op := k.isOpenMap_of_sigmaCompact G.2.2.1 G.2.1
  obtain ⟨⟨T0, e0, R0⟩, cof⟩ := allCurveTowerCofinalLevels_holds p Q K Ω M C k G.1 q0
  obtain ⟨T, e, R⟩ := (rep_holds_curveGroupHom p _ _ L _ ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, klF l c.1 G.1.2.2.2.2⟩ _ _ q).1
  have ju : ∀ v, j v ∈ U := fun v => (hL _).2 fun x m => (hj v x).trans (v.1.commutes ⟨x, m⟩)
  obtain ⟨ψ, a1, a2⟩ := key_exists_tower_hom_of_fixed_closure_map q.2.1 (Subgroup.subtype _) R0 R φ fun v => (H _ (ju v)).imp fun w h => ⟨fun x => (hj v _).symm.trans (h.1 x), h.2⟩
  obtain ⟨ψ', b1, b2⟩ := key_exists_tower_hom_of_fixed_closure_map q.2.1 (Subgroup.subtype _) R0 R .refl fun v => ⟨j v, fun x => (hj v x).symm, rfl⟩
  obtain ⟨V, le, oV, -, Q1, _, _, _, _, _, _, g, a, b, r, T1, i, sg, rc, rs, f, qu, -⟩ := cof hp hι G.2.2.2 ab T0 e0 R0
    (((MulAction.stabilizer _ z).comap (ProPGrothendieck.Ge M).subtype).map k) (op _ ((isOpen_stabilizer_algEquiv M z).preimage continuous_subtype_val))
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen oV).isCompact
  have E := allEquivariantEmbeddingUnique_holds inQ p _ Q1 a b (k.comp j).range sg hι T1 T (V.subgroupOf _) (r.comp (((k.comp j).range.subtype.comp (Subgroup.subtype _)).codRestrict V fun v => v.2))
    (ψ.comp i) (ψ'.comp i) f (oV.preimage continuous_subtype_val)
    (Subgroup.isOpen_mono (H₁ := ((U.map k).subgroupOf V).map r) (fun _ ⟨v, ⟨u, m, h⟩, h'⟩ => by
      obtain ⟨w, rfl⟩ := js u ((hL u).1 m)
      exact ⟨⟨⟨v.1, w, h⟩, v.2⟩, h'⟩) (r.isOpenMap_of_sigmaCompact rs rc _ ((op _ o).preimage continuous_subtype_val)))
    fun v y => ⟨(congrArg ψ (qu.1 _ y)).trans (a2 _ _), (congrArg ψ' (qu.1 _ y)).trans (b2 _ _)⟩
  obtain ⟨y, rfl⟩ := (R0.1 z).2 hz
  obtain ⟨y, rfl⟩ := (qu.2 y).2 fun v _ => e0.toRingHom.injective (by
    obtain ⟨u, m, h⟩ := le v.2
    exact (h ▸ R0.2 u y).trans m)
  rw [← a1, show ψ (i y) = ψ' (i y) from DFunLike.congr_fun E y, b1]
  rfl
theorem fixed_tower_holds : UB' := by
  intro p _ K Ω Q _ _ _ _ _ _ _ _ _ M C k hp ⟨ι⟩ G ab L f θ θ' ⟨S, hS⟩ I I' z hz
  have : CharZero K := ι.charZero
  have := G.1.2.2.2.1
  let U : Subgroup (ProPGrothendieck.Ge M) := ⨅ x ∈ S, (MulAction.stabilizer _ (θ.symm x)).comap (ProPGrothendieck.Ge M).subtype
  have o : IsOpen (U : Set (ProPGrothendieck.Ge M)) := by
    simp only [U, Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun x _ => (isOpen_stabilizer_algEquiv M _).preimage continuous_subtype_val
  refine ((θ.symm_apply_eq.1 (fixes_tower_of_commutes_open_subgroup hp ι G ab (θ'.trans θ.symm) U o (fun u m => ?_) z hz))).symm
  let t := (θ.symm.trans (u.1.restrictScalars K)).trans θ
  let s : ProPGrothendieck.Ge L := ⟨.ofRingEquiv (f := t.toRingEquiv) fun x => (hS.ge.trans (adjoin_le_iff.2 fun y hy => (congrArg θ
    (show u.1 (θ.symm y) = θ.symm y from Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 m y) hy)).trans (θ.apply_symm_apply y)) :
      _ ≤ (RingHom.eqLocusField t.toRingEquiv.toRingHom (.id Ω)).toIntermediateField t.commutes) x.2, AbsoluteGenusZero.algEquiv_mem_geometricGroup _⟩
  have e : ∀ x, s.1 x = θ (u.1 (θ.symm x)) := fun _ => rfl
  obtain ⟨v, v1, v2⟩ := I s
  obtain ⟨w, w1, w2⟩ := I' s
  obtain rfl : u = v := Subtype.ext (AlgEquiv.ext fun x => θ.injective (by rw [← v1, e, θ.symm_apply_apply]))
  refine ⟨w, fun x => θ.injective ?_, w2.trans v2.symm⟩
  change θ (u.1 (θ.symm (θ' x))) = θ (θ.symm (θ' (w.1 x)))
  rw [← e, w1, θ.apply_symm_apply]
theorem fixed_tower_of_lemmas (_hP : CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (_lf : LF) (_uq : InducingIsomorphismUnique) (_bc : GroupInvariantUnderConstantChange) : UB' := fixed_tower_holds
end ProPGrothendieck.HyperbolicCurves

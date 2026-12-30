import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CurveTowers.Floors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CurveTowers.FibreKilledByCharacters

noncomputable section
namespace ProPGrothendieck.SO.CurveTowers₂
open IntermediateField ProPGrothendieck.IR Filter Topology QuotientGroup
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E]
theorem exists_lift_fixing_algebraic {N N' : Subgroup E} [N.Normal] [N'.Normal] {k κ Ω : Type} [Field k] [Field κ] [Algebra k κ] [Field Ω] [Algebra k Ω] [IsAlgClosed κ] {ρ : (κ ≃ₐ[k] κ) →* E ⧸ N} {M : IntermediateField k Ω} {ρ' : (Ω ≃ₐ[M] Ω) →* E ⧸ N'} (h : IsCompleteCurveFloor p ρ M ρ')
    (R : Type) [Field R] [Algebra R k] [Algebra R κ] [Algebra R Ω] [IsScalarTower R k κ] [IsScalarTower R k Ω] {t} {e : E} (o : ρ t = e) : ∃ s, ρ' s = e ∧ ((∀ z, IsAlgebraic R z → t z = z) → ∀ z, IsAlgebraic R z → s z = z) := by
  obtain ⟨-, -, a, -, θ, b⟩ := h
  obtain ⟨⟨s, c⟩, d⟩ := b t
  obtain ⟨x, f⟩ := mk_surjective (ρ' s)
  obtain ⟨u, m, g⟩ := a.ge ⟨_, QuotientGroup.eq.1 ((d s x c f.symm).symm.trans o), rfl⟩
  refine ⟨s * u, by rw [map_mul, g, ← f]; simp, fun q z w => ?_⟩
  obtain ⟨y, rfl⟩ := (w.tower_top k).isIntegral.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) θ
  exact (congrArg s ((mem_Ge_iff_fixes_algebraic _ _).1 m _ (w.tower_top k))).trans ((c y).symm.trans (congrArg θ (q y ((isAlgebraic_algHom_iff (θ.restrictScalars R) θ.injective).1 w))))
variable [MeasureValuedCocycles.Pf E]
theorem padicHomsKillFibre_of_fixing_algebraic (ab : SingleIrreducibleLayer.CharacterFiniteOrderOverAlgebraic) (p2 : p ≠ 2) {M F : Type} [Field M] [CharZero M] [Field F] [CharZero F] [Algebra M F] [IsAlgClosure M F] (pt : SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ M) {i : (F ≃ₐ[M] F) →* E} (ic : Continuous i) {D : Subgroup E} (h : ∀ e ∈ D, ∃ s, i s = e ∧ ∀ z, IsAlgebraic ℚ z → s z = z) : PadicHomsKillFibre p D.subtype := by
  rintro U f cf u ⟨y, hy⟩
  have := IsAlgClosure.isAlgClosed M (K := F)
  have oH : IsOpen ((U.1.comap i : Subgroup _) : Set (F ≃ₐ[M] F)) := U.isOpen'.preimage ic
  let H : ClosedSubgroup (F ≃ₐ[M] F) := ⟨U.1.comap i, (U.1.comap i).isClosed_of_isOpen oH⟩
  have v := InfiniteGalois.fixingSubgroup_fixedField H
  have fd := (InfiniteGalois.isOpen_iff_finite (fixedField H.1)).1 (by rw [v]; exact oH)
  generalize fixedField H.1 = L at v fd
  have pL := (SingleIrreducibleLayer.closureStatement_holds _).2 pt L fd
  have : IsAlgClosure L F := ⟨inferInstance, inferInstance⟩
  obtain ⟨x, cx, hx⟩ := W.exists_continuous_hom_units_isOfFinOrder_imp p
  let r : (F ≃ₐ[L] F) →* _ := .mk' (·.restrictScalars M) fun _ _ => rfl
  let φ : (F ≃ₐ[L] F) →* U := (i.comp r).codRestrict U fun σ => (v.le σ.commutes : r σ ∈ H.1)
  obtain ⟨s, e, m⟩ := h y y.2
  have w : s ∈ H.1 := show i s ∈ U from (e.trans hy).symm ▸ u.2
  exact (congrArg f (Subtype.ext (e.trans hy).symm)).trans (hx _ (ab p L F ⟨x.comp (f.comp φ), cx.comp (cf.comp ((ic.comp (continuous_galois_monoidHom_of_apply_eq r fun _ _ => rfl)).subtype_mk _))⟩ p2 pL.1 pL (.ofRingEquiv (f := s.toRingEquiv) (v.ge w)) m))
theorem padicHomsKillFibre_of_curve_tower (ab : SingleIrreducibleLayer.CharacterFiniteOrderOverAlgebraic) (p2 : p ≠ 2) (N : ℕ → Subgroup E) [∀ i, (N i).Normal] (D : Subgroup E) (n : ℕ) : ∀ i (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [Algebra k κ] [IsAlgClosure k κ] (ρ : (κ ≃ₐ[k] κ) →* E ⧸ N i), SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ k → Continuous ρ →
    (∀ e ∈ D, ∃ s, ρ s = e ∧ ∀ z, IsAlgebraic ℚ z → s z = z) → N (i + n) = ⊥ → HasCurveFloors p N n i k κ ρ → PadicHomsKillFibre p D.subtype := by
  induction n with
  | zero =>
    intro i k κ _ _ _ _ _ _ ρ pt c h b _
    let l := QuotientGroup.lift (N i) (.id E) fun _ m => b.le m
    have cl : Continuous l := (QuotientGroup.isQuotientMap_mk (N i)).continuous_iff.2 continuous_id
    exact padicHomsKillFibre_of_fixing_algebraic ab p2 pt (i := l.comp ρ) (cl.comp c) fun e m => let ⟨s, a, d⟩ := h e m; ⟨s, congrArg l a, d⟩
  | succ n ih =>
    rintro i k κ _ _ _ _ _ _ ρ pt c h b ⟨Ω, _, _, _, M, ρ', f, g⟩
    have := IsAlgClosure.isAlgClosed k (K := κ)
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
    have : Module.IsTorsionFree M Ω := DivisionSemiring.to_moduleIsTorsionFree
    have : IsAlgClosure M Ω := ⟨inferInstance, f.1.2.2.2.1⟩
    obtain ⟨B, rfl⟩ := f.1.1
    exact ih _ _ Ω ρ' (W.field_condition_adjoin B pt) f.2.1 (fun e m => let ⟨_, a, d⟩ := h e m; (exists_lift_fixing_algebraic f ℚ a).imp fun _ o => ⟨o.1, o.2 d⟩) (by rwa [Nat.add_right_comm]) g
theorem totallyDisconnectedSpace_quotient_closed (N : Subgroup E) [N.Normal] [IsClosed (N : Set E)] : TotallyDisconnectedSpace (E ⧸ N) := totallyDisconnectedSpace_iff_connectedComponent_one.2 (Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, fun x m => by_contra fun o => by
  obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((isOpen_compl_singleton (x := x)).preimage continuous_mk) (Ne.symm o)
  obtain ⟨g, a, b⟩ := (OpenSubgroup.isClopen ⟨V.toSubgroup.map (mk' N), isOpenMap_coe _ V.isOpen⟩).connectedComponent_subset (one_mem _) m
  exact v a b⟩)
omit hp
theorem curveTowerKillsFibre_of (ab : SingleIrreducibleLayer.CharacterFiniteOrderOverAlgebraic) : CurveTowerKillsFibre := by
  rintro p _ K Ω E _ _ _ _ _ F _ A _ _ _ N _ i ρ p2 fg rfl - c - - n
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosure (adjoin K (A : Set Ω)) Ω := ⟨inferInstance, inferInstance⟩
  exact padicHomsKillFibre_of_curve_tower ab p2 N _ n i _ Ω ρ (W.field_condition_adjoin A ((SingleIrreducibleLayer.closureStatement_holds K).1 fg)) c fun e m => ⟨1, (map_one ρ).trans ((eq_one_iff e).2 m).symm, fun _ _ => rfl⟩
theorem movingTowerCurveCriterion_of (st : ST) (tg : CurveTowerKillsFibre) : MovingTowerCurveCriterion := by
  intro p _ K Ω E _ _ _ _ _ F _ A _ _ _ N _ i ρ p2 fg e cN c s u n b mo
  refine ⟨tg p K Ω E F A N i ρ p2 fg e cN c s u n b, fun kl => ?_⟩
  clear b
  induction n generalizing Ω i with
  | zero => trivial
  | succ n ih =>
    obtain ⟨Ω', _, _, _, _, _, M, ρ', A', f, e', u'⟩ := st p K Ω E F A N i ρ p2 fg e cN c s u (mo 0 n.succ_pos) kl
    obtain ⟨Y, g, g1, -, g3⟩ := (mo 0 n.succ_pos).1
    have : Algebra.IsAlgebraic (M.restrictScalars K) Ω' := f.1.2.2.2.1
    refine ⟨Ω', _, _, ‹_›, M, ρ', f, ih Ω' (M.restrictScalars K) A' (i + 1) ρ' e' (by rw [← show _ = N (i + 1) from g3]; exact cN.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage g1)) f.2.1 (mk_surjective.forall.2 fun x => (s x).elim fun t a => (exists_lift_fixing_algebraic f K a).imp fun _ o => o.1) u' (fun m l => ?_)
      fun U φ cφ v ⟨y, w⟩ => kl U φ cφ v ⟨⟨y, Subgroup.map_subtype_le _ (g3.ge y.2)⟩, w⟩⟩
    rw [Nat.add_right_comm]
    exact ⟨(mo _ (Nat.succ_lt_succ l)).1, (mo _ (Nat.succ_lt_succ l)).2.mono fun x ⟨⟨t, a, d⟩, q⟩ => ⟨(exists_lift_fixing_algebraic f K d).imp fun s o => ⟨(mem_Ge_iff_fixes_algebraic _ _).2 (o.2 ((mem_Ge_iff_fixes_algebraic _ _).1 a)), o.1⟩, q⟩⟩
theorem st_of (sp : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG → IsSubPadic p K) (nd : NodeGivesPadicHom) (lv : CodimensionOneCriterion) (vt : MarkedSurfaceGroups.TotalSpaceUnramifiedInCodimOne) : ST := by
  rintro p hp K Ω E _ _ _ _ _ F _ A _ _ _ N _ i ρ p2 fg e cN c s u ⟨⟨Y, f, f1, f2, f3⟩, mv⟩ kl
  have le : N (i + 1) ≤ N i := f3.ge.trans (Subgroup.map_subtype_le _)
  have : IsClosed (N (i + 1) : Set E) := f3 ▸ cN.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage f1)
  have := totallyDisconnectedSpace_quotient_closed (N (i + 1))
  have := isCompact_iff_compactSpace.1 cN.isCompact
  have := isGalois_of_isAlgClosed_of_charZero F
  have k : ∀ x, f x = 1 ↔ ((x.1 : E) : E ⧸ N (i + 1)) = 1 := fun x => by rw [eq_one_iff, ← f3]; exact (Subgroup.mem_map_iff_mem (x := x) (K := f.ker) (N i).subtype_injective).symm
  obtain ⟨j, hj⟩ : ∃ j : Y.Q →* E ⧸ N (i + 1), ∀ x, j (f x) = x.1 := ⟨f.liftOfSurjective f2 ⟨(mk' _).comp (N i).subtype, fun x => (k x).1⟩, fun x => f.liftOfRightInverse_comp_apply _ _ _ x⟩
  have cj : Continuous j := (f1.isClosedMap.isQuotientMap f1 f2).continuous_iff.2 ((continuous_mk.comp continuous_subtype_val).congr fun x => (hj x).symm)
  have ij : Function.Injective j := (injective_iff_map_eq_one j).2 (f2.forall.2 fun x o => (k x).2 ((hj x).symm.trans o))
  let q := QuotientGroup.map (N (i + 1)) (N i) (.id E) le
  have cq : Continuous q := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 continuous_mk
  have jr : q.ker = j.range := Subgroup.ext (mk_surjective.forall.2 fun x => ⟨fun o => ⟨_, hj ⟨x, (eq_one_iff x).1 o⟩⟩, fun ⟨y, o⟩ => (f2 y).elim fun z w => by rw [← o, ← w, hj]; exact (eq_one_iff z.1).2 z.2⟩)
  have nj : j.range.Normal := jr ▸ inferInstance
  have cc : IsClosed (↑(j.range ⊔ Subgroup.centralizer (j.range : Set (E ⧸ N (i + 1)))) : Set (E ⧸ N (i + 1))) := by
    rw [Subgroup.normal_mul]; exact ((isCompact_range cj).mul (Set.isClosed_centralizer _).isCompact).isClosed
  have inf : (j.range ⊔ Subgroup.centralizer (j.range : Set (E ⧸ N (i + 1)))).relIndex (((Ge F).map ρ).comap q) = 0 := by_contra fun o => by
    have : ((j.range ⊔ Subgroup.centralizer (j.range : Set (E ⧸ N (i + 1)))).subgroupOf (((Ge F).map ρ).comap q)).FiniteIndex := ⟨o⟩
    obtain ⟨V, a, b⟩ := isOpen_induced_iff.1 (Subgroup.isOpen_of_isClosed_of_finiteIndex ((j.range ⊔ Subgroup.centralizer (j.range : Set (E ⧸ N (i + 1)))).subgroupOf (((Ge F).map ρ).comap q))
      (cc.preimage continuous_subtype_val))
    obtain ⟨x, ⟨d, g⟩, v⟩ := (mv.and_eventually ((a.preimage continuous_mk).mem_nhds (b.ge (one_mem _) :))).exists
    obtain ⟨_, ⟨y, rfl⟩, z, z1, z2⟩ := Subgroup.mem_sup_of_normal_left.1 ((Set.ext_iff.1 b ⟨x, d⟩).1 v)
    obtain ⟨y, rfl⟩ := f2 y
    obtain ⟨w, w1, w2⟩ := g y y.2
    refine w2 ((eq_one_iff _).1 ?_)
    simp only [mk_mul, mk_inv, ← show _ = (x : E ⧸ N (i + 1)) from z2, hj]
    rw [mul_assoc _ z, ← z1 _ ⟨_, hj ⟨w, w1⟩⟩]; group
  have nf := nd p Y _ j cj ij nj (Subgroup.index_eq_zero_of_relIndex_eq_zero inf) fun U φ cφ v ⟨y, w⟩ => by
    obtain ⟨y, rfl⟩ := f2 y
    exact (congrArg φ (Subtype.ext (w.symm.trans (hj y)))).trans (kl (U.comap (mk' _) continuous_mk) (φ.comp (((mk' _).comp (Subgroup.subtype _)).codRestrict U fun x => x.2)) (cφ.comp ((continuous_mk.comp continuous_subtype_val).subtype_mk _))
      ⟨y, (Set.mem_of_eq_of_mem ((hj y).symm.trans w) v.2 :)⟩ ⟨y, rfl⟩)
  let P := (q.comp (.fst _ (Ω ≃ₐ[F] Ω))).eqLocus (ρ.comp (.snd _ _))
  have : T2Space (Ω ≃ₐ[F] Ω) := krullTopology_t2
  have : CompactSpace P := isCompact_iff_compactSpace.1 (isClosed_eq (cq.comp continuous_fst) (c.comp continuous_snd)).isCompact
  let a := (MonoidHom.fst _ _).comp P.subtype
  let π := (MonoidHom.snd _ _).comp P.subtype
  let j' := (j.prod 1).codRestrict P fun y => (jr.ge ⟨y, rfl⟩ :).trans (map_one ρ).symm
  have ca : Continuous a := continuous_fst.comp continuous_subtype_val
  have c1 : Continuous j' := (cj.prodMk continuous_const).subtype_mk _
  have c2 : Function.Injective j' := fun x y o => ij (congrArg a o)
  have c3 : Continuous π := continuous_snd.comp continuous_subtype_val
  have c4 : Function.Surjective π := fun t => (mk_surjective (ρ t)).elim fun x o => ⟨⟨(x, t), o⟩, rfl⟩
  have c5 : π.ker = j'.range := Subgroup.ext fun x => ⟨fun o => (jr.le (x.2.trans ((congrArg ρ o).trans (map_one ρ)))).imp fun y w => Subtype.ext (Prod.ext w (Eq.symm o)), by rintro ⟨y, rfl⟩; rfl⟩
  have c6 : a.ker ⊓ j'.range = ⊥ := eq_bot_iff.2 (by rintro _ ⟨o, y, rfl⟩; exact (congrArg j' ((injective_iff_map_eq_one j).1 ij y o)).trans (map_one j'))
  have c7 : ∀ t : Ω ≃ₐ[F] Ω, MarkedSurfaceGroups.MemCodimOneInertia K A t → t ∈ a.ker.map π := fun t o => ⟨⟨(1, t), (map_one q).trans (u t o).symm⟩, rfl, rfl⟩
  obtain ⟨Ω', _, _, _, _, _, M, C, θ, h, ι, A', ⟨m1, -, m3, m4, -, m6⟩, i1, i2, i3, i4, i5, i6⟩ := vt p K Ω Y.Q P F A j' π a.ker _ p2 (sp p K fg) e c1 c2 c3 c4 c5 inferInstance c6 c7 (lv p Y K Ω P F A j' π a.ker fg e c1 c2 c3 c4 c5 inferInstance c6 c7
    (Subgroup.relIndex_eq_zero_of_le_left (K := (j.range ⊔ Subgroup.centralizer (j.range : Set (E ⧸ N (i + 1)))).comap a) (sup_le (by rintro _ ⟨y, rfl⟩; exact Subgroup.mem_sup_left ⟨y, rfl⟩) fun x o => Subgroup.mem_sup_right (by rintro _ ⟨y, rfl⟩; exact congrArg a (o _ ⟨y, rfl⟩)))
      ((Subgroup.relIndex_comap ..).trans (Subgroup.relIndex_eq_zero_of_le_right (K := ((Ge F).map ρ).comap q) (fun x ⟨t, v, w⟩ => ⟨⟨(x, t), w.symm⟩, v, rfl⟩) inf))) fun x x1 U => by
    obtain ⟨_, ⟨y, v, rfl⟩, w⟩ := nf x x1 ⟨U.toSubgroup.map a, (MonoidHom.isOpenQuotientMap_of_isQuotientMap (ca.isClosedMap.isQuotientMap ca fun x => (s (q x)).elim fun t o => ⟨⟨(x, t), o.symm⟩, rfl⟩)).isOpenMap _ U.isOpen⟩
    exact ⟨y, v, fun r ⟨z, o, d⟩ => w r ⟨z, o, congrArg a d⟩⟩)
  have ah : ∀ t : Ge M, a (ι t) = j (h t) := fun t => congrArg a (i3 t).symm
  refine ⟨Ω', _, _, _, ‹_›, ‹_›, M, a.comp ι, A', ⟨⟨m1.1, m1.2.1, m1.2.2.1, m1.2.2.2.1, Set.finite_empty⟩, ca.comp i1, le_antisymm ?_ ?_, fun t => ?_, θ, fun t => ⟨((c4.comp i2) t).imp fun r (o : π (ι r) = t) y => o ▸ i4 r y, fun r x o w => ?_⟩⟩, i5, i6⟩
  · rintro _ ⟨t, m, rfl⟩
    obtain ⟨x, o⟩ := f2 (h ⟨t, m⟩)
    exact ⟨x, x.2, ((hj x).symm.trans (congrArg j o)).trans (ah _).symm⟩
  · rintro _ ⟨x, m, rfl⟩
    obtain ⟨t, o⟩ := m3 (f ⟨x, m⟩)
    exact ⟨t, t.2, (ah t).trans ((congrArg j o).trans (hj _))⟩
  · rw [MonoidHom.comp_apply, ah, map_eq_one_iff j ij, ← MonoidHom.mem_ker, m4, ← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.1]
    exact ⟨fun o => Subgroup.mem_sInf.2 fun U b => Subgroup.mem_sInf.1 o U ⟨b.1, b.2.1, b.2.2.1, fun V v _ => b.2.2.2 V v id⟩, fun o => Subgroup.mem_sInf.2 fun U b => Subgroup.mem_sInf.1 o U ⟨b.1, b.2.1, b.2.2.1, fun V v _ r d =>
      Subgroup.mem_sInf.1 (m4.le ((Set.mem_singleton_iff.1 (m6.ge ⟨V, v, rfl⟩)).le ⟨r, d, rfl⟩)) U b⟩⟩
  rw [show t = π (ι r) from AlgEquiv.ext fun y => θ.injective ((o y).trans (i4 r y).symm)]
  exact (ι r).2.symm.trans (congrArg q w)
end ProPGrothendieck.SO.CurveTowers₂

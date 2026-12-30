import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part15

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField Multiplicative ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] {Y Y' : Su p} {M : IntermediateField (Qb p) Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Y.Q}
  {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q} {V : Fin (r + 1) → ValuationSubring Ω} {a n : ℕ} {I : Set Y.Q} {π : Y.Q →* Y'.Q} {P : OpenSubgroup Y'.Q} {z : Fin (n + 2) → P.toSubgroup}
theorem exists_extension_to_closure_actsByRelation {L : IntermediateField (Qb p) Ω} [Algebra.IsAlgebraic L Ω] {k : Ge L →* P.toSubgroup} {T' : BranchedGaloisCover (Qb p) Y'.Q} {e : T'.KK →ₐ[Qb p] Ω} {N : Subfield T'.KK} {Z : Finset Ω}
    (rp : ∀ v w, e (T'.af (k v).1 w) = v.1 (e w)) (fl : ∀ z ∈ L, ∃ w, e w = z) (nq : ∀ c : ℚ_[p], algebraMap (Qb p) T'.KK (algebraMap _ _ c) ∈ N) (hZ : ∀ z ∈ Z, ∃ w ∈ N, e w = z) :
    ∀ τ ∈ {τ : RingAut T'.KK | (∀ a ∈ N, τ a = a) ∧ ∀ q, Commute τ (T'.af q)}, ∃ γ ∈ {γ : RingAut Ω | (∀ z ∈ Z, γ z = z) ∧
      (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) ∧ CurveTowers.ActsByRelation k γ (· = ·)}, ∀ z, γ (e z) = e (τ z) := by
  rintro τ ⟨τ1, τ2⟩
  let _ : Algebra T'.KK Ω := e.toRingHom.toAlgebra
  have := isAlgebraic_intermediateField_of_algebraMap_mem (A := L) e.fieldRange fun a => fl _ a.2
  have : IsAlgClosure T'.KK Ω := ⟨inferInstance, ⟨fun z => ((Algebra.IsIntegral.isIntegral (R := e.fieldRange) z).map_of_comp_eq (AlgEquiv.ofInjectiveField e).symm.toRingHom (.id Ω)
    (RingHom.ext fun w => congrArg Subtype.val ((AlgEquiv.ofInjectiveField e).apply_symm_apply w))).isAlgebraic⟩⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : RingAut Ω, ∀ w, γ (e w) = e (τ w) := ⟨_, IsAlgClosure.equivOfEquiv_algebraMap Ω Ω τ⟩
  refine ⟨γ, ⟨fun z o => ?_, fun c => by rw [← e.commutes, hγ, τ1 _ (nq c)], fun u => ?_⟩, hγ⟩
  · obtain ⟨w, a, rfl⟩ := hZ z o
    rw [hγ, τ1 w a]
  have g : ∀ w, γ (u.1 (γ.symm (e w))) = u.1 (e w) := τ.surjective.forall.2 fun w => by
    rw [← rp u (τ w), ← hγ w, γ.symm_apply_apply, ← rp, hγ]
    exact congrArg e (DFunLike.congr_fun (τ2 _).eq w)
  obtain ⟨u', f⟩ := exists_geometricGroup_eq_ringEquiv (M := L) ((γ.symm.trans u.1.toRingEquiv).trans γ) fun z o => by
    obtain ⟨w, rfl⟩ := fl z o
    exact (g w).trans (u.1.commutes ⟨_, o⟩)
  exact ⟨u', fun z => (f _).trans (congrArg (fun y => γ (u.1 y)) (γ.symm_apply_apply z)), Subtype.ext (T'.inj (RingEquiv.ext fun w => e.injective
    ((rp u w).trans ((g w).symm.trans ((f _).symm.trans (rp u' w).symm)))))⟩
omit [IsAlgClosed Ω] in
theorem comp_equivariant_and_fixed_mem_range {T : BranchedGaloisCover (Qb p) Y.Q} {ε : T.KK →ₐ[Qb p] Ω} (t : brT h T ε) (hs : Function.Surjective h) {T' : BranchedGaloisCover (Qb p) Y'.Q} {ι} (sb : IsKernelFixedSubtower T π T' ι) {L : IntermediateField (Qb p) Ω} {j : Ge L →* Ge M} {k : Ge L →* P.toSubgroup}
    (je : ∀ v z, (j v).1 z = v.1 z) (ke : ∀ v, (k v).1 = π (h (j v))) (lf : ∀ u, π (h u) ∈ P → ∃ v, j v = u) :
    (∀ v w, ε.comp ι (T'.af (k v).1 w) = v.1 (ε.comp ι w)) ∧ ∀ z, (∀ v, k v = 1 → v.1 z = z) → ∃ w, ε.comp ι w = z := by
  have k1 : ∀ s, π (h s) = 1 → ∃ v, j v = s ∧ k v = 1 := fun s o => (lf s (by rw [o]; exact P.one_mem)).imp fun v e => ⟨e, Subtype.ext ((ke v).trans (by rw [e, o]; rfl))⟩
  refine ⟨fun v w => by rw [ke, AlgHom.comp_apply, sb.2.2.2, t.1, je]; rfl, fun z o => ?_⟩
  obtain ⟨w, rfl⟩ := (t.2 z).1 fun s l => by
    obtain ⟨v, rfl, f⟩ := k1 s (by rw [show h s = 1 from l, map_one])
    exact (je v z).trans (o v f)
  obtain ⟨w, rfl⟩ := AlgHom.mem_fieldRange.1 (sb.2.2.1.ge ((tower_mem_fixedField_iff T _ w).2 (hs.forall.2 fun s l => by
    obtain ⟨v, rfl, f⟩ := k1 s l
    exact ε.injective ((t.1 _ w).trans ((je v _).trans (o v f))))))
  exact ⟨w, rfl⟩
omit [IsAlgClosed Ω] in
theorem mem_map_fx_iff_fixed {L : IntermediateField (Qb p) Ω} {k : Ge L →* P.toSubgroup} (ks : Function.Surjective k) {T' : BranchedGaloisCover (Qb p) Y'.Q} {e : T'.KK →ₐ[Qb p] Ω}
    (rp : ∀ v w, e (T'.af (k v).1 w) = v.1 (e w)) (fd : ∀ z, (∀ v, k v = 1 → v.1 z = z) → ∃ w, e w = z) {H : Subgroup Y'.Q} (le : H ≤ P.toSubgroup) (z : Ω) :
    z ∈ (fx (Qb p) T'.af H).map e ↔ ∀ u, (k u).1 ∈ H → u.1 z = z := by
  refine ⟨?_, fun o => ?_⟩
  · rintro ⟨w, o, rfl⟩ u l
    exact (rp u w).symm.trans (congrArg e ((tower_mem_fixedField_iff T' _ w).1 o _ l))
  · obtain ⟨w, rfl⟩ := fd z fun u l => o u (by rw [l]; exact H.one_mem)
    refine apply_mem_map_intermediateField_iff₂.2 ((tower_mem_fixedField_iff T' _ w).2 fun c l => ?_)
    obtain ⟨u, f⟩ := ks ⟨c, le l⟩
    obtain rfl : (k u).1 = c := congrArg Subtype.val f
    exact e.injective ((rp u w).trans (o u l))
theorem ker_eq_closure_normalClosure_cusp_pow (q : IsLevelOfPrimePowerOrder S a I π P z) : (π.subgroupComap P.toSubgroup).ker.map (P.toSubgroup.comap π).subtype =
    (Subgroup.normalClosure ((· ^ p ^ a) '' ⋃₀ Set.range fun i : Fin r => Set.range (S.c i.succ))).topologicalClosure := by
  refine .trans (b := π.ker) (le_antisymm ?_ fun y o => ⟨⟨y, show π y ∈ P by rw [show π y = 1 from o]; exact P.one_mem⟩, Subtype.ext o, rfl⟩) (le_antisymm ?_ ?_)
  · rintro _ ⟨w, o, rfl⟩
    exact congrArg Subtype.val o
  · exact q.2.2.1.trans_le (Subgroup.topologicalClosure_mono (Subgroup.normalClosure_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨_, ⟨i, rfl⟩, _, rfl⟩, rfl⟩)))
  · exact Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, s, rfl⟩, rfl⟩; exact map_cusp_pow_prime_pow_eq_one q i s)) (isClosed_eq q.1 continuous_const)
theorem continuous_subgroupOfEquivOfLe {G : Type} [Group G] [TopologicalSpace G] {A B : Subgroup G} (le : A ≤ B) : Continuous (Subgroup.subgroupOfEquivOfLe le) ∧ Continuous (Subgroup.subgroupOfEquivOfLe le).symm :=
  ⟨continuous_induced_rng.2 (show Continuous fun x : A.subgroupOf B => x.1.1 from continuous_subtype_val.comp continuous_subtype_val), continuous_induced_rng.2 (continuous_induced_rng.2 continuous_subtype_val)⟩
def brA {G : Type} [Group G] [TopologicalSpace G] {L : IntermediateField (Qb p) Ω} (k : Ge L →* G) (Z : Finset Ω) (O : Subgroup G) (ψ : O →* ℂ_[p]) : Prop :=
  (∀ V, IsPlaceTrivialOnConstants (Qb p) V → AbsoluteGenusZero.InertiaImage k V = {1} ∨ ∃ y : O, y.1 ∈ AbsoluteGenusZero.InertiaImage k V ∧ ψ y ≠ 1) ∧ ∃ (d : Ge L) (o : k d ∈ O) (m s : ℕ) (y : Fin (s + 2) → O) (C : IntermediateField (Qb p) Ω),
    IsPrimitiveRoot (ψ ⟨_, o⟩) (p ^ (m + 1)) ∧ ψ ^ p ^ (m + 1) = 1 ∧ CurveTowers.A.IsFreeProPOn₂ p y ∧ (∀ z, z ∈ C ↔ ∀ u, k u ∈ ψ.ker.map O.subtype → u.1 z = z) ∧
    CurveTowers.M.HasConjugateTails {γ | (∀ z ∈ Z, γ z = z) ∧ (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) ∧ CurveTowers.ActsByRelation k γ (· = ·)} C d.1.toRingEquiv m (s + 1)
theorem exists_level_Mq_and_Ob {𝓘} (mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M C h) {T : BranchedGaloisCover (Qb p) Y.Q} {ε : T.KK →ₐ[Qb p] Ω} (t : brT h T ε) (m : brM h S V) (q : IsLevelOfPrimePowerOrder S a I π P z) {T' : BranchedGaloisCover (Qb p) Y'.Q} {ι} (sb : IsKernelFixedSubtower T π T' ι) {N} (md : IsModelSubfield T N)
    {Z : Finset Ω} (hZ : ∀ z ∈ Z, ∃ w ∈ N, ε w = z) (ob : ∀ U, A.FirstTwoGenerateQuotient z U → ∃ O : OpenSubgroup Y'.Q, O.toSubgroup ≤ U.toSubgroup.map P.toSubgroup.subtype ∧
      ContainsCharacterBall p fun ψ => CoverCharacterCondition T' (N.comap ι.toRingHom) O.toSubgroup ψ ∧ ∀ q, ∃ (k : ℕ) (d : O.toSubgroup), d = π (cu S 0 q) ^ k ∧ ψ d ≠ 1) : ∃ l : LayerWithFilledCusps h, l.HasMarkedFilledCusps 𝓘 a ∧ l.LevelOrbitCondition Z := by
  obtain ⟨L, j, k, hL, je, ke, lf, ⟨C', 𝓙, mc'⟩, nn, cs⟩ := level_is_curve_group (q2_gh mc).1 m q
  have mq := ker_eq_closure_normalClosure_cusp_pow q
  obtain ⟨πc, πs, πk, -, fe, -, -, -, -, -, lo⟩ := q
  have : CompactSpace P.toSubgroup := isCompact_iff_compactSpace.1 P.isClosed.isCompact
  suffices key : ∀ U, A.FirstTwoGenerateQuotient z U → ∃ O ≤ U.toOpenSubgroup, ContainsCharacterBall p (brA k Z O.toSubgroup) from ⟨{ O := P.comap π πc, P := P.toSubgroup, r := n, x := z, q := π.subgroupComap P.toSubgroup, L := L, k := k, fe := ⟨fe, ⟨C', 𝓙, mc'⟩, nn⟩, lk := ⟨hL, fun u v _ e => Subtype.ext
    ((congrArg (fun w => π (h w)) (Subtype.ext (AlgEquiv.ext fun x => (e x).trans (je v x).symm))).trans (ke v).symm)⟩ }, ⟨Set.range fun i : Fin r => Set.range (S.c i.succ), Set.range_subset_iff.2 fun i => mc.2.2.2.2.2.ge ⟨_, (m.1 _).1, (m.1 _).2.1.symm⟩, mq⟩, key⟩
  intro U rd
  obtain ⟨O, le, bl⟩ := ob U rd
  have le' : O.toSubgroup ≤ P.toSubgroup := le.trans (Subgroup.map_subtype_le (H := P.toSubgroup) U.toSubgroup)
  let φ := Subgroup.subgroupOfEquivOfLe le'
  obtain ⟨c1, c2⟩ : Continuous φ ∧ Continuous φ.symm := continuous_subgroupOfEquivOfLe le'
  obtain ⟨rp, fd⟩ := comp_equivariant_and_fixed_mem_range t mc.2.2.1 sb je ke lf
  have fl : ∀ z ∈ L, ∃ w, ε.comp ι w = z := fun z o => fd z fun v _ => v.1.commutes ⟨z, o⟩
  have nz : ∀ w ∈ N, ∃ y ∈ N.comap ι.toRingHom, ε.comp ι y = ε w := fun w o => by
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 (sb.2.2.1.ge ((tower_mem_fixedField_iff T _ w).2 fun d _ => (tower_mem_fixedField_top_iff T w).1 (md.2.1.le (subset_adjoin _ _ o)) d))
    exact ⟨y, o, rfl⟩
  have nq : ∀ c : ℚ_[p], algebraMap (Qb p) T'.KK (algebraMap _ _ c) ∈ N.comap ι.toRingHom := fun c => md.1.elim fun B e => e.ge (Subfield.subset_closure (.inr ⟨c, (ι.commutes _).symm⟩))
  generalize ε.comp ι = e at rp fd fl nz
  refine ⟨O.comap P.toSubgroup.subtype continuous_subtype_val, fun y o => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (le o), Bl_of_continuous_mulEquiv φ c1 c2 ?_ bl⟩
  rintro ψ ⟨⟨d, b, d1, d2, tc⟩, cp⟩
  refine ⟨fun W w => (cs W w).imp_right ?_, ?_⟩
  · rintro ⟨q, o⟩
    obtain ⟨c, y, y1, y2⟩ := cp q
    exact ⟨φ.symm y, (o _).2 ⟨ofAdd 1 ^ c, y1.trans (by rw [map_pow, ← conj_pow, map_pow, cu])⟩, y2⟩
  obtain ⟨v, f⟩ := mc'.2.2.1 ⟨d.1, le' d.2⟩
  replace f : (k v).1 = d.1 := congrArg Subtype.val f
  obtain ⟨s, y, y1, y2⟩ := (lo O le').2.1
  rw [y2] at tc
  have kv : ∀ y : P.toSubgroup, y ∈ (ψ.comp φ.toMonoidHom).ker.map (Subgroup.subtype _) ↔ y.1 ∈ ψ.ker.map O.toSubgroup.subtype := fun y =>
    ⟨fun ⟨w, a, b⟩ => ⟨φ w, a, congrArg Subtype.val b⟩, fun ⟨w, a, b⟩ => ⟨φ.symm w, a, Subtype.ext b⟩⟩
  refine ⟨v, show (k v).1 ∈ O by rw [f]; exact d.2, b, s, φ.symm ∘ y, (fx (Qb p) T'.af (ψ.ker.map O.toSubgroup.subtype)).map e, (congrArg (fun w => IsPrimitiveRoot (ψ w) _) (Subtype.ext f)).mpr d1,
    MonoidHom.ext fun w => DFunLike.congr_fun d2 (φ w), isFreeProPOn_comp_equiv φ.symm c2 c1 y1, fun z => (mem_map_fx_iff_fixed mc'.2.2.1 rp fd ((Subgroup.map_subtype_le _).trans le') z).trans (forall_congr' fun u => imp_congr_left (kv _).symm),
    CurveTowers.M.hasConjugateTails_map e ?_ (fun _ => .rfl) (fun z => (rp v z).symm.trans (by rw [f])) tc⟩
  exact have := mc'.1.2.2.2.1; exists_extension_to_closure_actsByRelation rp fl nq fun z o => (hZ z o).elim fun w a => (nz w a.1).imp fun _ b => ⟨b.1, b.2.trans a.2⟩
theorem characterBallWithTails_of_markedLayerLemma (fl : ProPGrothendieck.CurveTowers.A.P.MarkedLayerLemma) (ot : TowerMembers) : A.OrdinaryOrbitLemma := by
  classical
  intro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 p2 fe mc g1 od Z hZ
  have : Pf Q := {}
  obtain ⟨G, x0, y0, ne⟩ := q2_gh mc
  obtain ⟨g, n, S, V, T, ε, m, t, gn⟩ := exists_surface_tower_genus p2 G
  obtain ⟨rfl, n0⟩ := genus_eq_one_and_cusps_ne_zero G ne m g1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero n0
  let Y : Su p := { Q := Q, g := 1, nn := fun _ => 2, odd := p2, pro := S.pro, sf := ⟨fun _ => le_rfl, (CuspidalExtension.unitriangular_CU_holds p 1 _ Q S (by omega)).1,
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).toFinset, by rw [Set.Finite.coe_toFinset]; exact S.dense⟩ }
  obtain ⟨v, D, y, na, vc, ym, dy, mk⟩ := exists_frame_in_tower (Y := Y) G t m rfl gn od
  obtain ⟨Z', z1, z2⟩ := fieldMapsAct_holds p Ω Q M C r x h 𝓘 p2 fe mc
  obtain ⟨N, md, nz⟩ := exists_Md_containing (Y := Y) G t (Z ∪ Z') (fun z o => (Finset.mem_union.1 o).elim (hZ z) (z1 z)) fun γ g a b => (z2 γ g (fun z o => a z (Finset.mem_union_right _ o)) b).imp fun _ o => o.2.1
  obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_compatible_primitiveRoots p (Qb p)
  refine (ot p Y T v D y (fl p Y Y T v D y n S (.id _) T (.id _ _) mk ⟨continuous_id, Function.surjective_id, SetLike.ext fun z => iff_of_true (AlgHom.mem_fieldRange.2 ⟨z, rfl⟩) ((tower_mem_fixedField_iff T _ z).2 fun d o => ?_), fun _ _ => rfl⟩
    fun d o => (show d = 1 from o) ▸ one_mem _) na vc ym dy ζ n S hζ mk N md).mono fun a ⟨Y', π, P, n, z, I, T', ι, q, sb, ob⟩ => exists_level_Mq_and_Ob (Y := Y) mc t m q sb md (fun z o => nz z (Finset.mem_union_left _ o)) ob
  rw [show d = 1 from o, map_one]
  rfl
end ProPGrothendieck.CurveTowers.A.P

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CurveStabilizer
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.SheetUnits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.SplitCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves IntermediateField Topology
open scoped Pointwise
open Cardinal in
theorem nonempty_ringEquiv_complex₂ (p : ℕ) [Fact p.Prime] : Nonempty (Qb p ≃+* ℂ) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _)) (Cardinal.eq.1 (mk_complex ▸ le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le (mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))) aleph0_le_continuum)) (continuum_le_cardinal_of_module ℚ_[p] _)))
theorem exists_normal_four_cosets_of_commutator_not_mem {G : Type} [Group G] (N I : Subgroup G) [N.Normal] {e : ℕ} (h : N.index = 5 ^ e) (i : ∀ a ∈ I, ∀ b ∈ I, a * b * a⁻¹ * b⁻¹ ∈ N) {a b : G} (n : a * b * a⁻¹ * b⁻¹ ∉ N) :
    ∃ M : Subgroup G, N ≤ M ∧ I ≤ M ∧ M.Normal ∧ ∃ c : Fin 4 → G, ∀ i j, (c i)⁻¹ * c j ∈ M → i = j := by
  have := Fact.mk Nat.prime_five
  have : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero (h.trans_ne (by simp))
  have g : IsPGroup 5 (G ⧸ N) := .of_card h
  have := g.isNilpotent
  have k : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ N ↔ (a * b * (a : G ⧸ N)⁻¹ * (b : G ⧸ N)⁻¹ : G ⧸ N) = 1 := fun a b => (QuotientGroup.eq_one_iff _).symm
  obtain ⟨M, m, l⟩ := (eq_top_or_exists_le_coatom (I.map (QuotientGroup.mk' N))).resolve_left fun o => n (by
    obtain ⟨x, u, v⟩ := o.ge (Subgroup.mem_top (a : G ⧸ N))
    obtain ⟨y, w, z⟩ := o.ge (Subgroup.mem_top (b : G ⧸ N))
    rw [k, ← v, ← z]
    exact (k x y).1 (i x u y w))
  have := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent m
  obtain ⟨f, o⟩ := g.index M
  have f0 : f ≠ 0 := by rintro rfl; exact m.1 (Subgroup.index_eq_one.1 o)
  rw [← M.index_comap_of_surjective (QuotientGroup.mk'_surjective N)] at o
  have : Finite (G ⧸ M.comap (QuotientGroup.mk' N)) := Nat.finite_of_card_ne_zero (o.trans_ne (by simp))
  have := Fintype.ofFinite (G ⧸ M.comap (QuotientGroup.mk' N))
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 4) (β := G ⧸ M.comap (QuotientGroup.mk' N)) (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact ((show 4 ≤ 5 by omega).trans (Nat.le_self_pow f0 5)).trans o.ge)
  exact ⟨M.comap (QuotientGroup.mk' N), fun x u => by rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 u]; exact one_mem _, Subgroup.map_le_iff_le_comap.1 l, inferInstance,
    fun i => (c i).out, fun i j u => c.injective (by rwa [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at u)⟩
theorem exists_commutator_not_mem_Nu_of_isOpen {q : ℕ} [Fact q.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} {C} (cv : Cv L C) (ι : algebraicClosure K Ω →+* PadicAlgCl q)
    (n : ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L C q) {U : Subgroup (Ge L)} (o : IsOpen (U : Set (Ge L))) : ∃ x ∈ U, ∃ y ∈ U, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L C q := by
  have := cv.2.2.2.1
  have := compactSpace_Ge L
  obtain ⟨G, _, _, _, _, j, j1, j2, j3⟩ := mvQ (N := MaxProPUnramifiedKernel L C q) ⟨fun x u g => Subgroup.mem_sInf.2 fun U v => v.1.1 _ (Subgroup.mem_sInf.1 u U v) g⟩
    (by rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)
  have k : IsStableUnramifiedProPQuotient L C q j := ⟨j1, j2, j3.ge, j3 ▸ normal_map_Nu L C q⟩
  obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt L k
  have e : ∀ x y, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L C q ↔ j x * j y ≠ j y * j x := fun x y => by simp [← j3, mul_inv_eq_iff_eq_mul]
  have nb : ∃ x y : G, x * y ≠ y * x := let ⟨x, y, u⟩ := n; ⟨_, _, (e x y).1 u⟩
  obtain ⟨b1, -, b2⟩ := curveProP_openSubgroups_holds q G K Ω L C _ cv k
  obtain ⟨b3, _⟩ := b2 ⟨ι⟩ j3 nb
  obtain ⟨_, ⟨x, u, rfl⟩, _, ⟨y, v, rfl⟩, w⟩ := klC b1 b3 nb (U := U.map j) ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (j1.isClosedMap.isQuotientMap j1 j2)).isOpenMap _ o)
  exact ⟨x, u, y, v, (e x y).2 w⟩
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A A₁ : CurveWithCusps X} {H : Subgroup X.Au} {V : X.ValuationRings}
theorem Gm_and {P Q : X.Au → Prop} : AutomorphismCondition X P → AutomorphismCondition X Q → AutomorphismCondition X fun s => P s ∧ Q s := fun ⟨S, a, b⟩ ⟨T, c, d⟩ =>
  ⟨S ∪ T, a.union c, fun s m => ⟨b s (Fx_le_Fx_of_subset (by grind) m), d s (Fx_le_Fx_of_subset (by grind) m)⟩⟩
theorem Op_iff_of_Le (l : A.IsCoveringWithSameCusps A₁) (H) : A₁.IsCoveringGroup H ↔ A.IsCoveringGroup H ∧ H ≤ A₁.J := ⟨fun ⟨a, b, c⟩ => ⟨⟨a.trans l.1.1, b, fun V v n s m e => c V v (l.2 ▸ n) s (l.1.2.2 V v n s m e) e⟩, a⟩,
  fun ⟨⟨_, b, c⟩, d⟩ => ⟨d, b, fun V v n s m => c V v (l.2 ▸ n) s (l.1.1 m)⟩⟩
theorem op_inf_group_of_le (l : A.IsCoveringWithSameCusps A₁) (o : A.IsCoveringGroup H) : A₁.IsCoveringGroup (H ⊓ A₁.J) := ⟨inf_le_right, Gm_and o.2.1 l.1.2.1, fun V v n s m e => ⟨o.2.2 V v (l.2 ▸ n) s (l.1.1 m) e, m⟩⟩
theorem exists_transcendental_group_le_fixing_insert (A : CurveWithCusps X) : ∃ t, Transcendental (Qb p) t ∧ A.J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := let ⟨_, _, e, t, m, a⟩ := A.lv
  ⟨t, a, e.le.trans (Fx_le_Fx_of_subset (Set.insert_subset (.inl m) Set.subset_union_right))⟩
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Hy_of_Le (l : A.IsCoveringWithSameCusps A₁) (h : A.IsHyperbolic₂) : A₁.IsHyperbolic₂ := fun q hq => by
  have := Fact.mk hq
  obtain ⟨S, f, j, t, t1, t2⟩ := A.lv
  have a := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem X.dim (adjoin (Qb p) S) (subset_adjoin _ _ t1) t2
  have g := fg_adjoin_of_finite (F := Qb p) f
  replace j := (range_adjoin_eq_Fx_union_Cs (K := Qb p) S).trans j.symm
  generalize adjoin (Qb p) S = L at *
  have := a.2
  have n : ∀ g, A.NormalisesGroupAndCusps (restrictScalarsToAut L g) := fun g => geometric_le_curveStabilizer A (j.le ⟨⟨g, (mem_Ge_iff_fixes_algebraic _ _).2 fun x a => (isAlgebraic_Qb_iff_mem_Cs.1 a).elim fun c e => e ▸ (g.restrictScalars (Qb p)).commutes c⟩, rfl⟩)
  obtain ⟨e1⟩ := nonempty_ringEquiv_complex₂ p
  obtain ⟨e2⟩ := nonempty_ringEquiv_complex₂ q
  obtain ⟨H, o, r, ⟨e, i⟩, x, x1, y, y1, c⟩ := h q hq
  obtain ⟨x, rfl⟩ := j.ge x1
  obtain ⟨y, rfl⟩ := j.ge y1
  obtain ⟨x, x1, y, y1, c⟩ := exists_commutator_not_mem_Nu_of_isOpen (q := q) (C := diC L A) ⟨g, a.1, eq_bot_of_isAlgClosed_of_isAlgebraic _, a.2, finite_comap_cusps j⟩
    ((e1.trans e2.symm).toRingHom.comp (IsAlgClosed.lift : algebraicClosure (Qb p) X.Ω →ₐ[Qb p] Qb p).toRingHom) ⟨x, y, fun m => c (by
      simpa using Subgroup.mem_sInf.1 m (H.comap (restrictScalarsToAutOnGe L)) ⟨⟨fun u m g => by simpa using (show _ ∈ H from r.conj_mem ⟨_, j.le ⟨u, rfl⟩⟩ m ⟨_, j.le ⟨g, rfl⟩⟩)⟩, isOpen_comap_restrictScalarsToAutOnGe o.2.1, ⟨e, by rw [Subgroup.index_comap, j, i]⟩,
        fun V v c u k => o.2.2 V (Pl_iff_Pl_padic.1 v) (mt (comap_mem_cusps_iff n V).2 c) _ (j.le ⟨u, rfl⟩) ((inertia_iff_restrictScalarsToAutOnGe_smul_eq (Pl_iff_Pl_padic.1 v) u).1 k)⟩)⟩ (isOpen_comap_restrictScalarsToAutOnGe l.1.2.1)
  obtain ⟨U, ⟨u1, u2, ⟨e, u3⟩, u4⟩, c⟩ : ∃ U ∈ _, _ ∉ U := by_contra fun o => c (Subgroup.mem_sInf.2 fun U m => by_contra fun k => o ⟨U, m, k⟩)
  have m := fun s => Subgroup.mem_map_iff_mem (K := U) (x := s) (restrictScalarsToAutOnGe_injective L)
  refine ⟨_, op_inf_group_of_le l (H := U.map (restrictScalarsToAutOnGe L)) ⟨(U.map_le_range _).trans j.le, ?_, fun V v c s k e => ?_⟩, ⟨fun s k g => ⟨?_, (g * s * g⁻¹).2⟩⟩, ?_, _, x1, _, y1, fun k => c ((m _).1 (by simpa using k.1))⟩
  · obtain ⟨W, w, k⟩ := (mem_nhds_subtype _ _ _).1 (u2.mem_nhds U.one_mem)
    obtain ⟨T, k'⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 w
    refine (Gm_and (go_geo A).2 (Q := (· ∈ X.PointwiseFixingSubgroup T)) ⟨T, T.finite_toSet, fun s m => Fx_le_Fx_of_subset Set.subset_union_left m⟩).imp fun R a => ⟨a.1, fun s o => ?_⟩
    obtain ⟨s, rfl⟩ := j.ge (a.2 s o).1
    exact (m s).2 (k (k' _ (mem_Fx_iff_forall_apply_eq.1 (a.2 _ o).2)))
  · obtain ⟨s, rfl⟩ := j.ge k
    exact (m s).2 (u4 V (Pl_iff_Pl_padic.2 v) (mt (comap_mem_cusps_iff n V).1 c) s ((inertia_iff_restrictScalarsToAutOnGe_smul_eq v s).2 e))
  · obtain ⟨u, a, b⟩ := k.1
    obtain ⟨v, c⟩ := j.ge (l.1.1 g.2)
    exact ⟨_, u1.conj_mem u a v, by rw [map_mul, map_mul, map_inv, b, c]; rfl⟩
  · rw [Subgroup.inf_relIndex_right, ← Subgroup.map_comap_eq_self (l.1.1.trans j.ge), Subgroup.relIndex_map_map_of_injective _ _ (restrictScalarsToAutOnGe_injective L)]
    exact ((Nat.dvd_prime_pow hq).1 (u3 ▸ Subgroup.relIndex_dvd_index_of_normal U _)).imp fun _ => And.right
variable (hp : p ≠ 2)
include hp
theorem relIndex_ne_zero_of_Op (o : A.IsCoveringGroup H) : H.relIndex A.J ≠ 0 := let ⟨t, a, b⟩ := exists_transcendental_group_le_fixing_insert A
  fun e => ((kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 t H a (o.1.trans b) o.2.1).1 (Subgroup.relIndex_eq_zero_of_le_right b e)
theorem exists_level_group_eq_of_op (o : A.IsCoveringGroup H) : ∃ A₁, A.IsCoveringWithSameCusps A₁ ∧ A₁.J = H := by
  obtain ⟨t, a, b⟩ := exists_transcendental_group_le_fixing_insert A
  obtain ⟨S, f, k⟩ := o.2.1
  obtain ⟨T, g, e, -⟩ := exists_finite_eq_Fx_union ev_holds₂ hp a (Set.mem_insert t X.ConstantField₃) f (U := H) (fun s m => k s (Fx_le_Fx_of_subset (by grind) m)) (o.1.trans b)
  obtain ⟨R, r, h⟩ := A.fin
  have : Finite (A.J ⧸ H.subgroupOf A.J) := Nat.finite_of_card_ne_zero (relIndex_ne_zero_of_Op hp o)
  refine ⟨⟨H, A.C, ⟨insert t T, g.insert t, e.trans (congrArg _ (by grind)), t, .inl rfl, a⟩, fun V m => ⟨(A.st V m).1, fun s u => (A.st V m).2 s (o.1 u)⟩,
    _, Set.finite_univ.image2 (fun (c : A.J ⧸ H.subgroupOf A.J) W => c.out.1⁻¹ • W) r, fun V m => ?_⟩, ⟨o, rfl⟩, rfl⟩
  obtain ⟨s, u, v⟩ := h V m
  have := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((⟨s, u⟩ : A.J) : A.J ⧸ H.subgroupOf A.J))
  exact ⟨_, Subgroup.mem_subgroupOf.1 this, _, trivial, _, v, (mul_smul _ _ _).symm⟩
theorem exists_sheet_at_place (A : CurveWithCusps X) (v : IsPlaceTrivialOnConstants ℚ_[p] V) : ∃ t ρ b, A.IsDiscSheet₂ t V ρ b := by
  obtain ⟨t, a, b⟩ := exists_transcendental_group_le_fixing_insert A
  obtain ⟨-, L, -, e1, e2, -⟩ := (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 t A.J a b (go_geo A).2
  have e := Set.ext_iff.1 e2
  obtain ⟨⟨u, hu⟩, -, q⟩ := lp_cg padicSimpson_w0 p X hp L t ((e t).2 fun s m => (mem_Fx_insert_Cs_iff.1 (b m)).1) a (e1 ▸ (go_geo A).2) V v
  obtain ⟨u0, -, q⟩ := q u hu
  have m := (V.valuation_le_one_iff _).1 hu.2.1.le
  have z := (ev_eq_zero_iff_valuation_lt_one v m).2 hu.2.1
  obtain ⟨T, f, h⟩ := A.fin
  obtain ⟨ρ, c, k⟩ := exists_sheet_of_unramified hp (transcendental_of_valuation_lt_one₂ v u0 hu.2.1) (J := A.J) (fun s m => mem_Fx_insert_Cs_iff.2 ⟨(e u).1 hu.1 s m, (mem_Fx_insert_Cs_iff.1 (b m)).2⟩) (go_geo A).2 ((f.image (X.ev · u)).sdiff (t := {0})) v m
    (fun o => o.2 z) fun s m o => e1.le ((((q u hu.1 1 (pow_one _).symm).2 one_ne_zero).2 u (pow_one u) s m o).2 (mem_Fx_insert_Cs_iff.1 m).1)
  refine ⟨u, ρ, c, transcendental_of_valuation_lt_one₂ v u0 hu.2.1, fun s m => mem_Fx_iff_forall_apply_eq.2 fun _ o => o ▸ (e u).1 hu.1 s m, z, ⟨k.1, k.2.1, k.2.2.1, fun y o => ⟨id, (k.2.2.2.1 y o).2⟩, k.2.2.2.2⟩, fun W w o => by_contra fun n => ?_⟩
  obtain ⟨s, a, d⟩ := h W o
  have q := ev_smul_apply_of_fixes_c w.1.1 (mem_Fx_insert_Cs_iff.1 (b a)).2 w.1.2.1
  rw [(e u).1 hu.1 s a] at q
  exact (k.2.2.2.1 _ w.1.2.2).1 ⟨⟨_, d, q⟩, n⟩
theorem Nr_exists_mul_smul_place_eq (A : CurveWithCusps X) (v : IsPlaceTrivialOnConstants ℚ_[p] V) : HyperbolicCurves.HoldsNearIdentity₃ X fun g => ∃ s ∈ A.J, (s * g) • V = V := by
  obtain ⟨t, ρ, b, a, -, z, k, -⟩ := exists_sheet_at_place hp A v
  refine ⟨{t, b}, Set.toFinite _, fun g m => ?_⟩
  have m1 := mem_Fx_iff_forall_apply_eq.1 m t (.inl rfl)
  have t1 := k.2.1.1.2.1
  have e := ev_smul_apply_eq_res_ev v g t1
  rw [m1, z, map_zero, ← z] at e
  have f := ev_smul_apply_eq_res_ev v g ((k.2.2.2.1 _ k.2.1.1.2.2).2.2 V ⟨v, t1, rfl⟩).1
  rw [mem_Fx_iff_forall_apply_eq.1 m b (.inr rfl)] at f
  simpa only [mul_smul] using exists_smul_eq_of_ev_eq a k (W := g • V) ⟨⟨Pl_smul_valuationSubring v g, m1 ▸ apply_mem_smul_valuationSubring_iff.2 t1, e ▸ k.2.1.1.2.2⟩, by
    rw [f, ← map_one (X.res g), ← map_sub, norm_padicAbsGaloisGroup_apply]; exact k.2.1.2⟩ k.2.1 e
theorem Nr_Nm (A : CurveWithCusps X) : HyperbolicCurves.HoldsNearIdentity₃ X A.NormalisesGroupAndCusps := by
  obtain ⟨S, f, j, -⟩ := A.lv
  obtain ⟨T, r, h⟩ := A.fin
  choose! R r1 r2 using fun W (m : W ∈ T ∩ A.C) => Nr_exists_mul_smul_place_eq hp A (A.st W m.2).1
  have k : ∀ g ∈ X.PointwiseFixingSubgroup (S ∪ ⋃ W ∈ T ∩ A.C, R W), (∀ s ∈ A.J, g * s * g⁻¹ ∈ A.J) ∧ ∀ V ∈ A.C, g • V ∈ A.C := fun g m => by
    have a : ∀ s ∈ A.J, g * s * g⁻¹ ∈ A.J := fun s o => j.ge (mem_Fx_iff_forall_apply_eq.2 fun x u => by
      have : s (g⁻¹ x) = g⁻¹ x := mem_Fx_iff_forall_apply_eq.1 (j.le o) _ (u.imp (fun u => by rwa [mem_Fx_iff_forall_apply_eq.1 (inv_mem m) x (.inl u)]) fun ⟨c, e⟩ => ⟨_, e ▸ c_res_eq_apply_c g⁻¹ c⟩)
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
    refine ⟨a, fun V v => ?_⟩
    obtain ⟨s, b, c⟩ := h V v
    have d := (A.st V v).2 s b
    obtain ⟨u, e, w⟩ := r2 _ ⟨c, d⟩ g (Fx_le_Fx_of_subset ((Set.subset_biUnion_of_mem (u := R) (Set.mem_inter c d)).trans Set.subset_union_right) m)
    have := (A.st _ d).2 _ (inv_mem (mul_mem e (a s b)))
    rw [← w, smul_smul, smul_smul] at this
    convert this using 2
    group
  refine ⟨_, f.union ((r.inter_of_left _).biUnion r1), fun g m => ⟨fun s => ⟨fun o => ?_, (k g m).1 s⟩, fun V => ⟨fun o => ?_, (k g m).2 V⟩⟩⟩
  · simpa [mul_assoc] using (k _ (inv_mem m)).1 _ o
  · simpa using (k _ (inv_mem m)).2 _ o
theorem commutator_stabilizer_mem_of_Op (v : IsPlaceTrivialOnConstants ℚ_[p] V) (o : A.IsCoveringGroup H) {a b} (a1 : a ∈ A.J) (a2 : a • V = V) (b1 : b ∈ A.J) (b2 : b • V = V) : a * b * a⁻¹ * b⁻¹ ∈ H := by
  obtain ⟨t, ρ, c, ht, le, z, k, -⟩ := exists_sheet_at_place hp A v
  replace le : A.J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := fun s m => mem_Fx_iff_forall_apply_eq.2 fun x o => o.elim (mem_Fx_iff_forall_apply_eq.1 (le m) x) (mem_Fx_iff_forall_apply_eq.1 ((go_geo A).1 m) x)
  obtain ⟨-, L, -, e1, e2, -⟩ := (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 t H ht (o.1.trans le) o.2.1
  have tL : t ∈ L := (Set.ext_iff.1 e2 t).2 fun s m => (mem_Fx_insert_Cs_iff.1 (le (o.1 m))).1
  obtain ⟨⟨u, hu⟩, -, q⟩ := lp_cg padicSimpson_w0 p X hp L t tL ht (e1 ▸ o.2.1) V v
  obtain ⟨u0, q1, q2⟩ := q u hu
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  obtain ⟨n, hn⟩ := q1 t tL t0
  have n0 : 0 < n := (zpow_lt_one_iff_right_of_lt_one₀ ((Valuation.pos_iff _).2 u0) hu.2.1).1 (hn ▸ (ev_eq_zero_iff_valuation_lt_one v k.2.1.1.2.1).1 z)
  lift n to ℕ using n0.le
  replace n0 : n ≠ 0 := by omega
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t (Nat.pos_of_ne_zero n0)
  have r0 : r ≠ 0 := fun e => t0 (by simp [e, n0])
  have m : a * b * a⁻¹ * b⁻¹ = a * b * (b * a)⁻¹ := by group
  refine e1.le ((((q2 _ tL n (by simpa using hn)).2 n0).2 r rfl _ (le (mul_mem (mul_mem (mul_mem a1 b1) (inv_mem a1)) (inv_mem b1))) (by
    simp only [mul_smul, inv_smul_eq_iff.2 a2.symm, inv_smul_eq_iff.2 b2.symm, a2, b2])).2 ?_)
  obtain ⟨x, -, c⟩ := sl_mu n0 r0 (mem_Fx_insert_Cs_iff.1 (le (inv_mem a1))).1
  obtain ⟨y, -, d⟩ := sl_mu n0 r0 (mem_Fx_insert_Cs_iff.1 (le (inv_mem b1))).1
  have : a⁻¹ (b⁻¹ r) = b⁻¹ (a⁻¹ r) := by rw [c, d, map_mul, map_mul, c, d, (mem_Fx_insert_Cs_iff.1 (le (inv_mem a1))).2, (mem_Fx_insert_Cs_iff.1 (le (inv_mem b1))).2]; ring
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
  simp
theorem exists_Le_C4 (h : A.IsHyperbolic₂) (c : V ∈ A.C) : ∃ A₁, A.IsCoveringWithSameCusps A₁ ∧ A₁.C4 := by
  obtain ⟨H, o, r, ⟨e, i⟩, a, a1, b, b1, n⟩ := h 5 Nat.prime_five
  obtain ⟨M, m1, m2, m3, f, hf⟩ := exists_normal_four_cosets_of_commutator_not_mem (H.subgroupOf A.J) (MulAction.stabilizer A.J V) i (fun a u b v => commutator_stabilizer_mem_of_Op hp (A.st V c).1 o a.2 u b.2 v) (a := ⟨a, a1⟩) (b := ⟨b, b1⟩) n
  have l : H ≤ M.map A.J.subtype := fun s m => ⟨⟨s, o.1 m⟩, m1 m, rfl⟩
  obtain ⟨A₁, u, v⟩ := exists_level_group_eq_of_op hp (A := A) (H := M.map A.J.subtype) ⟨Subgroup.map_subtype_le _, o.2.1.imp fun _ k => ⟨k.1, fun s m => l (k.2 s m)⟩, fun W w n s m e => l (o.2.2 W w n s m e)⟩
  refine ⟨A₁, u, fun i => f i • V, fun i => ⟨u.2 ▸ (A.st V c).2 _ (f i).2, fun j s m e => ?_⟩⟩
  obtain ⟨s, m', rfl⟩ := v.le m
  have := m2 (show (f j)⁻¹ * s * f i ∈ MulAction.stabilizer A.J V by rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]; exact e)
  refine (hf j i ?_).symm
  simpa [mul_assoc] using mul_mem this (inv_mem (m3.conj_mem s m' (f i)⁻¹))
omit hp in
theorem levelsRanksParameters_holds : LevelsRanksParameters := fun _ _ _ hp A => ⟨fun _ => exists_level_group_eq_of_op hp, fun _ l => ⟨le_antisymm (le_sInf fun _ o _ m => (Subgroup.mem_sInf.1 m _ (op_inf_group_of_le l o)).1) (sInf_le_sInf fun H o => ((Op_iff_of_Le l H).1 o).1), Hy_of_Le l,
  fun ⟨V, h⟩ => ⟨V, fun i => ⟨l.2 ▸ (h i).1, fun j s m => (h i).2 j s (l.1.1 m)⟩⟩, relIndex_ne_zero_of_Op hp l.1, Op_iff_of_Le l⟩, Nr_Nm hp A, fun _ v => ⟨exists_sheet_at_place hp A v, Nr_exists_mul_smul_place_eq hp A v⟩, fun h ⟨_, c⟩ => exists_Le_C4 hp h c⟩
end ProPGrothendieck.CurvesOverTowers

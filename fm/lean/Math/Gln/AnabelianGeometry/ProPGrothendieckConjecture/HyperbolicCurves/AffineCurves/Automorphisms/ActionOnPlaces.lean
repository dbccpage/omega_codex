import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SurfaceGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DecompositionGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Places.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Cusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.InnerAutomorphisms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {C : Set (ValuationSubring M)}
theorem nearOne_smul_place_eq {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {R : X.Au → Prop} (h : PadicSimpsonCocycles.AutomorphismCondition X R) : HoldsNearIdentity₃ X fun s => ∃ g, R g ∧ s • V = g • V := by
  obtain ⟨S, f, h⟩ := h
  obtain ⟨U, hU⟩ := exists_openSubgroup_res_lift_stabilizer v f
  obtain ⟨T, hT⟩ := (mem_nhds_one_galois_iff_exists_finset (F := ℚ_[p]) (Ω := Qb p) U).1 (U.isOpen.mem_nhds U.one_mem)
  refine ⟨S ∪ X.c '' T, f.union (T.finite_toSet.image _), fun s m => ?_⟩
  obtain ⟨a, a1, a2, a3⟩ := hU _ (hT (X.res s) fun x o => X.c.injective ((c_res_eq_apply_c s x).trans (mem_Fx_iff_forall_apply_eq.1 m _ (.inr ⟨x, o, rfl⟩))))
  refine ⟨s * a⁻¹, h _ (mem_Fx_iff_forall_apply_eq.2 fun z o => o.elim (mem_Fx_iff_forall_apply_eq.1 (mul_mem (Fx_le_Fx_of_subset Set.subset_union_left m) (inv_mem a1)) z) (mem_Fx_iff_forall_apply_eq.1 (res_eq_one_iff_fixes_Cs.1 ?_) z)), ?_⟩
  · rw [map_mul, map_inv, a3, mul_inv_cancel]
  · rw [mul_smul, inv_smul_eq_iff.2 a2.symm]
theorem nr_and₂ {R R' : X.Au → Prop} (a : HoldsNearIdentity₃ X R) (b : HoldsNearIdentity₃ X R') : HoldsNearIdentity₃ X fun s => R s ∧ R' s :=
  let ⟨S, f, a⟩ := a; let ⟨S', f', b⟩ := b
  ⟨S ∪ S', f.union f', fun s m => ⟨a s (Fx_le_Fx_of_subset Set.subset_union_left m), b s (Fx_le_Fx_of_subset Set.subset_union_right m)⟩⟩
theorem nearOne_and_inv {R : X.Au → Prop} (a : HoldsNearIdentity₃ X R) : HoldsNearIdentity₃ X fun s => R s ∧ R s⁻¹ := a.imp fun _ a => ⟨a.1, fun s m => ⟨a.2 s m, a.2 _ (inv_mem m)⟩⟩
theorem nearOne_forall_mem_finite {I : Type} {D : Set I} (f : D.Finite) {R : I → X.Au → Prop} (a : ∀ i, HoldsNearIdentity₃ X (R i)) : HoldsNearIdentity₃ X fun s => ∀ i ∈ D, R i s := by
  choose S h k using a
  exact ⟨⋃ i ∈ D, S i, f.biUnion fun i _ => h i, fun s m i o => k i s (Fx_le_Fx_of_subset (Set.subset_biUnion_of_mem o) m)⟩
theorem nr_mapsTo_of_fg (h : M.FG) : HoldsNearIdentity₃ X fun s => ∀ z ∈ M, s z ∈ M := by
  obtain ⟨S, rfl⟩ := h
  refine ⟨S, S.finite_toSet, fun s a z m => ?_⟩
  induction m using adjoin_induction with
  | mem z m => rw [mem_Fx_iff_forall_apply_eq.1 a z m]; exact subset_adjoin _ _ m
  | algebraMap z => exact c_res_eq_apply_c s z ▸ IntermediateField.algebraMap_mem _ _
  | add _ _ _ _ u v => rw [map_add]; exact add_mem u v
  | inv _ _ u => rw [map_inv₀]; exact inv_mem u
  | mul _ _ _ _ u v => rw [map_mul]; exact mul_mem u v
theorem inv_conj_mem_fx_of_mapsTo {s g : X.Au} (h : ∀ z ∈ M, s z ∈ M) (m : g ∈ X.PointwiseFixingSubgroup M) : s⁻¹ * g * s ∈ X.PointwiseFixingSubgroup M :=
  mem_Fx_iff_forall_apply_eq.2 fun z o => (congrArg s.symm (mem_Fx_iff_forall_apply_eq.1 m _ (h z o))).trans (s.symm_apply_apply z)
theorem nearOne_smul_place_comap_mem (v : Cv M C) : HoldsNearIdentity₃ X fun s => ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap M _) ∈ C → (s • V).comap (algebraMap M _) ∈ C := by
  have := v.2.2.2.1
  have : ∀ c : ValuationSubring M, HoldsNearIdentity₃ X fun s => ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap M _) = c → (s • V).comap (algebraMap M _) = c := fun c => by
    by_cases h : ∃ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W ∧ W.comap (algebraMap M _) = c
    · obtain ⟨W, w, rfl⟩ := h
      refine (nr_and₂ (nearOne_smul_place_eq w (gm_mem_fx_of_fg v.1)) (nearOne_and_inv (nr_mapsTo_of_fg v.1))).imp fun _ a => ⟨a.1, fun s m V _ e => ?_⟩
      obtain ⟨⟨g, g1, g2⟩, -, b⟩ := a.2 s m
      obtain ⟨t, t1, rfl⟩ := (comap_eq_comap_iff_exists_smul_eq W V).1 e
      exact (comap_eq_comap_iff_exists_smul_eq _ _).2 ⟨_, mul_mem (inv_conj_mem_fx_of_mapsTo b t1) g1, by rw [mul_smul, ← g2, ← mul_smul, ← mul_smul, inv_inv, inv_mul_cancel_right]⟩
    · exact ⟨∅, Set.finite_empty, fun s _ V a e => (h ⟨V, a, e⟩).elim⟩
  refine (nearOne_forall_mem_finite v.2.2.2.2 this).imp fun _ a => ⟨a.1, fun s m V b c => ?_⟩
  rwa [a.2 s m _ c V b rfl]
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {k : ProPGrothendieck.Ge M →* Q}
omit [IsTopologicalGroup Q] in
theorem nearOne_exists_induced_group_hom (G : IsProPCurveGroup p C k) : HoldsNearIdentity₃ X fun s => (∀ z ∈ M, s z ∈ M) ∧ ∃ (r : ProPGrothendieck.Ge M → ProPGrothendieck.Ge M) (q : Q →* Q), Continuous q ∧ ∀ u, (∀ z, s ((r u).1 z) = u.1 (s z)) ∧ q (k u) = k (r u) := by
  have := G.1.2.2.2.1
  have := compactSpace_Ge M
  refine (nr_and₂ (nr_mapsTo_of_fg G.1.1) (nearOne_smul_place_comap_mem G.1)).imp fun _ a => ⟨a.1, fun s m => ⟨(a.2 s m).1, ?_⟩⟩
  obtain ⟨a, b⟩ := a.2 s m
  obtain ⟨r0, hc, hr⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom (M := M) (M' := M) (((s : X.Ω →+* X.Ω).comp (algebraMap M _)).codRestrict M fun z => a z.1 z.2) (s : X.Ω →+* X.Ω) fun _ => rfl
  let r : ProPGrothendieck.Ge M →* ProPGrothendieck.Ge M := (r0.comp (ProPGrothendieck.Ge M).subtype).codRestrict _ fun u => AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed M _
  have h1 : Continuous r := (hc.comp continuous_subtype_val).subtype_mk _
  have h3 : ∀ u z, s ((r u).1 z) = u.1 (s z) := fun u z => hr u.1 z
  obtain ⟨q, q1, q2⟩ := CurveSurfaceGroup.as_lift k (k.comp r) G.2.1 G.2.2.1 (G.2.1.comp h1) fun u hu => G.2.2.2.ge (Subgroup.mem_sInf.2 fun U ⟨u1, u2, ⟨e, u3⟩, u4⟩ =>
    Subgroup.mem_sInf.1 (G.2.2.2.le hu) (U.comap r) ⟨u1.comap r, u2.preimage h1, by rw [U.index_comap]; exact exists_eq_pow_of_dvd_prime_pow Fact.out (u3 ▸ U.relIndex_dvd_index_of_normal _), fun V v n t ht => by
      have w := Pl_smul_valuationSubring (Pl_Qb_iff_Pl_padic.1 v) s⁻¹
      refine u4 (s⁻¹ • V) (Pl_Qb_iff_Pl_padic.2 w) (fun o => n (by simpa using b _ w o)) _ ((inertia_iff_decomposition w _).2 fun z => ?_)
      rw [mem_smul_valuationSubring_iff_inv_apply_mem, mem_smul_valuationSubring_iff_inv_apply_mem, inv_inv, h3]
      exact (inertia_iff_decomposition (Pl_Qb_iff_Pl_padic.1 v) _).1 ht _⟩)
  exact ⟨r, q, q1, fun u => ⟨h3 u, q2 u⟩⟩
theorem exists_ch_openSubgroup_le [CompactSpace Q] (hP : ProP p Q) {g n : ℕ} {a b : Fin g → Q} {x : Fin n → Q} (h : CurveSurfaceGroup.Pre p a b x) (N : OpenSubgroup Q) : ∃ O : OpenSubgroup Q, O ≤ N ∧ SubgroupLayerCondition O.toSubgroup := by
  have := Subgroup.finiteIndex_of_finite_quotient (H := N.toSubgroup)
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ N.isClosed)
  obtain ⟨e, he⟩ := hP _ o inferInstance
  have := QuotientGroup.discreteTopology o
  let H := {t : Q →* Q ⧸ N.toSubgroup.normalCore // IsLocallyConstant t}
  have : Finite H := Finite.of_injective (fun t : H => (t.1 ∘ a, t.1 ∘ b, t.1 ∘ x)) fun t t' e => Subtype.ext (by
    simp only [Prod.mk.injEq] at e
    refine (h.2 _ (.of_card he) (t'.1 ∘ a) (t'.1 ∘ b) (t'.1 ∘ x) ?_).unique ⟨t.2, congrFun e.1, congrFun e.2.1, congrFun e.2.2⟩ ⟨t'.2, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have := congrArg t'.1 h.1
    simpa [CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def] using this)
  have c : ∀ κ : MulAut Q, Continuous κ → ∀ u ∈ ⨅ t : H, t.1.ker, κ u ∈ ⨅ t : H, t.1.ker := fun κ c u m =>
    Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 m ⟨t.1.comp κ.toMonoidHom, t.2.comp_continuous c⟩
  have o' : IsOpen ((⨅ t : H, t.1.ker : Subgroup Q) : Set Q) := by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun q => q.2 {1}
  refine ⟨⟨_, o'⟩, fun u m => Subgroup.normalCore_le _ ((QuotientGroup.eq_one_iff u).1
    (Subgroup.mem_iInf.1 m ⟨QuotientGroup.mk' _, (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk⟩)), fun κ hκ u => ⟨fun m => ?_, c κ hκ u⟩⟩
  simpa using c κ.symm (hκ.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv)) _ m
theorem exists_pre_of_grp [CompactSpace Q] [TotallyDisconnectedSpace Q] {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic M Ω]
    (hι : Nonempty (k →+* Qb p)) (hM : ∃ g, IsFunctionFieldOfGenus k M g) {S : Finset (Place k M)} {π : (Ω ≃ₐ[M] Ω) →* Q} (h : CurveSurfaceGroup.Grp p S π) :
    ∃ (g : ℕ) (a b : Fin g → Q) (x : Fin S.card → Q), CurveSurfaceGroup.Pre p a b x := by
  obtain ⟨_, _, _, _, -⟩ := hM
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  exact ⟨_, pk p k M Ω Q π S hι h⟩
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_pre_ne_zero_of_cusp [CompactSpace Q] [TotallyDisconnectedSpace Q] (G : IsProPCurveGroup p C k) : ∃ (g n : ℕ) (a b : Fin g → Q) (x : Fin n → Q), CurveSurfaceGroup.Pre p a b x ∧
    ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap M _) ∈ C → n ≠ 0 := by
  have : CharZero (algebraicClosure (Qb p) X.Ω) := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have : IsAlgClosed (algebraicClosure (Qb p) X.Ω) := IsAlgClosure.isAlgClosed (Qb p)
  obtain ⟨gn, hA, -, -, ψ, S, hψ, -, -, hS, hN⟩ := geometricGroup_comparison p (Qb p) X.Ω M C G.1
  obtain ⟨g, a, b, x, h⟩ := exists_pre_of_grp (π := k.comp ψ.toMonoidHom) (S := S) ⟨(IsAlgClosed.lift : _ →ₐ[Qb p] Qb p).toRingHom⟩ gn
    ⟨G.2.1.comp hψ, G.2.2.1.comp ψ.surjective, fun γ => by rw [← hN, ← G.2.2.2]; rfl⟩
  exact ⟨_, _, a, b, x, h, fun V v m => Finset.card_ne_zero.2 ⟨⟨V.comap (algebraMap (CurvesBelowTowersStatements.GeometricFunctionField M) X.Ω), fun z => (Pl_Qb_iff_Pl_padic.2 v).2 _ (mem_algebraicClosure_iff.1 z.2), fun q => v.1 (top_le_iff.1 fun z _ =>
    ProSigmaSurfaceGroups.mem_valuationSubring_of_isAlgebraic (A := CurvesBelowTowersStatements.GeometricFunctionField M) V (fun w => q.ge trivial) (hA.isAlgebraic z))⟩, (hS _).2 m⟩⟩
theorem galoisActionAndLayers_of (co : ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules) (rp : ProPGrothendieck.HyperbolicCurves.ExistsUnramifiedContinuousMap) : ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers := by
  intro p _ X hp Q _ _ _ _ _ _ A ⟨M, C, k, G, hJ, hI⟩
  have := G.1.2.2.2.1
  have hP := (compact_totallyDisconnected_proP_of_qt M (qt_of_gh G)).2.2
  have pk : ∀ s ∈ A.J, ∀ u : ProPGrothendieck.Ge M, (∀ z, s z = u.1 z) → A.π s = k u := fun s m u e => by
    obtain ⟨u', a, b⟩ := hI s m
    rw [← b, show u' = u from Subtype.ext (AlgEquiv.ext fun z => (a z).symm.trans (e z))]
  have su : ∀ q, ∃ s ∈ A.J, A.π s = q := fun q => by
    obtain ⟨u, rfl⟩ := G.2.2.1 q
    have m : (algEquivMulEquivFixing X M u.1).1 ∈ A.J := hJ.ge (algEquivMulEquivFixing X M u.1).2
    exact ⟨_, m, pk _ m u fun _ => rfl⟩
  obtain ⟨g, n, a, b, x, h, hn⟩ := exists_pre_ne_zero_of_cusp G
  refine ⟨su, fun s κ κ' e e' => MulEquiv.ext fun q => ?_, fun N => ⟨?_, exists_ch_openSubgroup_le hP h N, fun V => nearOne_smul_place_eq V.2.1 (gm_and_homomorphismSpace (homomorphismSpace_gm_of_rc A.mp.rc) (A.mp.con N))⟩, fun ⟨s, _, s', _, ab⟩ ⟨V, v, t, t1, t2, t3⟩ => ?_⟩
  · obtain ⟨u, m, rfl⟩ := su q
    exact (e.2 u m).2.2.symm.trans (e'.2 u m).2.2
  · obtain ⟨T, hT⟩ := (mem_nhds_one_galois_iff_exists_finset {γ | k (geometricGroupEquiv₂ M γ) ∈ N}).1 ((N.isOpen.preimage (G.2.1.comp (continuous_geometricGroupEquiv M))).mem_nhds (by simp))
    have o : ∀ z : X.Ω, HoldsNearIdentity₃ X fun s => ∀ γ : X.Ω ≃ₐ[M] X.Ω, s (γ z) = γ z := fun z => ⟨_, (minpoly M z).rootSet_finite X.Ω, fun s m γ => mem_Fx_iff_forall_apply_eq.1 m _ (by
      rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z)), Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])⟩
    refine (nearOne_and_inv (nr_and₂ (nearOne_exists_induced_group_hom G) (nearOne_forall_mem_finite T.finite_toSet o))).imp fun _ c => ⟨c.1, fun s m => ?_⟩
    obtain ⟨⟨⟨c1, r, q, -, c2⟩, -⟩, ⟨d1, r', q', d0, d2⟩, d3⟩ := c.2 s m
    refine ⟨q'.toMulEquiv q (MonoidHom.ext (G.2.2.1.forall.2 fun u => ?_)) (MonoidHom.ext (G.2.2.1.forall.2 fun u => ?_)), ⟨d0, fun u m => ?_⟩, G.2.2.1.forall.2 fun u => ?_⟩
    · rw [MonoidHom.comp_apply, (d2 _).2, (c2 _).2]
      exact congrArg k (Subtype.ext (AlgEquiv.ext fun z => s.injective (s⁻¹.injective (by rw [(c2 _).1, (d2 _).1]; simp))))
    · rw [MonoidHom.comp_apply, (c2 _).2, (d2 _).2]
      exact congrArg k (Subtype.ext (AlgEquiv.ext fun z => s⁻¹.injective (s.injective (by rw [(d2 _).1, (c2 _).1]; simp))))
    · have w : s * u * s⁻¹ ∈ A.J := hJ ▸ inv_conj_mem_fx_of_mapsTo d1 (hJ ▸ m)
      refine ⟨w, hJ ▸ inv_conj_mem_fx_of_mapsTo c1 (hJ ▸ m), ?_⟩
      obtain ⟨u', e, f⟩ := hI u m
      rw [← f]
      exact (pk _ w _ fun z => s⁻¹.injective (by rw [(d2 _).1]; simpa using e (s⁻¹ z))).trans (d2 u').2.symm
    · show (k u)⁻¹ * q' (k u) ∈ N
      rw [(d2 _).2, ← map_inv, ← map_mul]
      refine hT (u⁻¹ * r' u).1 fun z m => u.1.symm_apply_eq.2 (s⁻¹.injective (((d2 u).1 z).trans ?_))
      rw [d3 z m, show s⁻¹ z = z from d3 z m 1]
  obtain ⟨u, e, f⟩ := hI t t1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hn V v (by_contra fun m => t3 (f ▸ G.2.2.2.ge (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 V (Pl_Qb_iff_Pl_padic.2 v) m u
    ((inertia_iff_decomposition v u.1).2 fun z => (smul_valuationSubring_eq_iff₂.1 t2 z).symm.trans (by rw [show t z = u.1 z from e z]))))))
  have fr := CurveSurfaceGroup.as_free h
  have l : 2 ≤ g + g + n := not_lt.1 fun l => ab (ProSigmaSurfaceGroups.mul_comm_of_freeSys_lt_two hP fr l _ _)
  refine ⟨eq_bot_iff.2 fun c m => MarkedGraphOfGroups.as_center hp hP ⟨by omega, by omega, h⟩ (Subgroup.mem_center_iff.1 m), fun O => ?_⟩
  obtain ⟨l', z, hz⟩ := FreeGroupTowers.two_le_rank_and_exists_freeSys_of_isOpen ⟨hp, hP, l, _, fr⟩ O.isOpen
  exact ⟨_, fun i => z i, Nat.le_of_succ_le_succ l', O.isOpen, exists_index_openSubgroup_eq_pow_of_proP Fact.out hP, z, fun _ => rfl, fun P _ _ i α => by simpa only [funext_iff, Function.comp] using hz P i α⟩
end ProPGrothendieck.HyperbolicCurves

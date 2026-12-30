import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.GradedPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Steps.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.GroupAlgebraFiltration.Main

namespace ProPGrothendieck.SO.F
open Filter Topology ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.ProcyclicUniformWeights Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Pointwise
theorem lc_st {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) {x : Y.Q} (o : x ≠ 1) : ∃ T : Subgroup Z.E, IsClosed (T : Set Z.E) ∧ HoldsForPowersOnAllLayers p (T.map Z.κ) x ∧ ∀ e q, Z.κ e x ∈ Cyc (q * x * q⁻¹) → e ∈ T := by
  have k1 : ∀ e, Continuous (Z.κ e) := fun e => (k_con Z).comp (.prodMk_right e)
  have c0 : IsClosed {e | Z.κ e x ∈ Cyc x} := (Subgroup.isClosed_topologicalClosure _).preimage ((k_con Z).comp (.prodMk_left x))
  let M₀ : Submonoid Z.E := ⟨⟨{e | Z.κ e x ∈ Cyc x}, fun {a b} u v => by
    rw [Set.mem_ofPred_eq, map_mul]
    exact Subgroup.topologicalClosure_minimal _ (t := (Cyc x).comap (Z.κ a).toMonoidHom) (Subgroup.zpowers_le.2 u) ((Subgroup.isClosed_topologicalClosure _).preimage (k1 a)) v⟩,
    by rw [Set.mem_ofPred_eq, map_one]; exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)⟩
  let M : Subgroup Z.E := ⟨M₀, fun {a} u => closure_minimal (by rintro _ ⟨n, rfl⟩; exact pow_mem (S := M₀) u n) c0 ((closure_range_zpow_eq_pow a).le (subset_closure ⟨-1, zpow_neg_one a⟩))⟩
  have nm : ∀ O : Subgroup Y.Q, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O → (O.map Z.j).Normal := fun O c => ⟨by rintro _ ⟨q, u, rfl⟩ e; exact ⟨_, c.2 _ (k1 e) q u, (Z.inn e q).1⟩⟩
  have := nm ⊤ ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  refine ⟨(⊤ : Subgroup Y.Q).map Z.j ⊔ M, Subgroup.normal_mul ((⊤ : Subgroup Y.Q).map Z.j) M ▸ ((isCompact_univ.image Z.con.1).mul c0.isCompact).isClosed, ⟨o, fun O n c m => ?_⟩, fun e q h => ?_⟩
  · have := nm O c
    have := O.quotient_finite_of_isOpen c.1
    refine ⟨(O.map Z.j ⊔ M).map Z.κ, Subgroup.map_mono (sup_le_sup_right (Subgroup.map_mono le_top) _), fun z => ?_, ?_⟩
    · rw [← Subgroup.relIndex_comap] at z
      refine Nat.card_ne_zero.2 ⟨inferInstance, .of_surjective (fun r : Y.Q ⧸ O => QuotientGroup.mk ⟨Z.j r.out, Subgroup.mem_sup_left ⟨_, trivial, rfl⟩⟩) (QuotientGroup.mk_surjective.forall.2 fun ⟨e, u⟩ => ?_)⟩
        (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map _ _) z)
      obtain ⟨_, ⟨q, -, rfl⟩, a, v, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 u
      refine ⟨q, QuotientGroup.eq.2 (show (Z.j _)⁻¹ * (Z.j q * a) ∈ O.map Z.j ⊔ M from ?_)⟩
      rw [← mul_assoc, ← map_inv, ← map_mul]
      exact Subgroup.mul_mem_sup ⟨_, QuotientGroup.eq.1 (QuotientGroup.out_eq' _), rfl⟩ v
    rintro _ ⟨e, u, rfl⟩
    refine ⟨H.apply_mem_iff_of_cr c (k1 e), fun l l' a b => ?_⟩
    obtain ⟨_, ⟨q, w, rfl⟩, e, v, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 u
    obtain ⟨X, cX, rfl, r, -⟩ := (AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (C.proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.2.1 x
    obtain ⟨s, t⟩ := r.ge v
    have m' := c.2 _ (k1 e) _ m
    have E : ∀ {l : Y.Q → ℤ_[p]}, IsZeroExtendedHom O l → l (Z.κ (Z.j q * e) (X (ofAdd 1) ^ n)) = s.toAdd * l (X (ofAdd 1) ^ n) := fun {l} h => by
      have := h.2.2 _ (mul_mem (mul_mem w m') (inv_mem w)) _ w
      rw [inv_mul_cancel_right, h.2.2 _ w _ m', add_comm] at this
      rw [map_mul, k_j, MulAut.mul_apply, MulAut.conj_apply, ← add_right_cancel this]
      rcases eq_or_ne n 0 with rfl | n0
      · simp [show l 1 = 0 by simpa using U.form_pow_eq_mul h O.one_mem 0]
      rw [map_pow (Z.κ e), ← t, ← map_pow] at m' ⊢
      rw [← map_pow, ← ofAdd_nsmul, nsmul_one] at m ⊢
      exact mul_left_cancel₀ (Nat.cast_ne_zero.2 n0) ((fn_lin ⟨X, cX⟩ h m (t := (s ^ n).toAdd) m').trans (by rw [toAdd_pow, nsmul_eq_mul, mul_assoc]; rfl))
    rw [E a, E b]; ring
  · rw [← mul_inv_cancel_left (Z.j q) e]
    refine Subgroup.mul_mem_sup ⟨q, trivial, rfl⟩ (show Z.κ _ x ∈ Cyc x from ?_)
    rw [← map_inv, map_mul, k_j]
    simpa [mul_assoc] using U.conj_mem_cyclicClosure_conj h q⁻¹
theorem lc_of (gs : ExistsInertiaFamily) (fx : NormalSubgroupNodeGivesNode) (fu : NearIdentityNodeStatement) (c6 : C6) (cn : GeometricInertiaCommonNode) : LC := by
  intro p _ Y Z W d h2 so mo
  obtain ⟨𝓦, Θ, sw⟩ := gs p Y Z W d
  obtain ⟨_, ⟨I, i1, e, e1, e2, rfl⟩, inf⟩ := c6 p Y Z 𝓦 Θ h2 sw so mo
  obtain ⟨x, hx⟩ := cn p Y Z 𝓦 Θ h2 sw so mo
  obtain ⟨N, hN⟩ := fu p Y x
  obtain ⟨T, cT, nd, hT⟩ := lc_st Z (hx _ ⟨I, i1, e, e1, e2, rfl⟩).1
  obtain ⟨P, hP⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : Z.E))
    (P := fun e q => (Z.κ e q)⁻¹ * q ∈ N) fun q _ => (((k_con Z).inv.mul continuous_snd).tendsto' _ 1 (by simp)).eventually_mem N.mem_nhds_one))
  let D := Z.pr.ker ⊓ T.normalCore
  have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
  obtain ⟨y, h⟩ := fx p Y (D.map Z.κ) _ (compactness_condition_map Z.con.1 Z.con.2.1 (fun e q => (Z.inn e q).1) ((isClosed_singleton.preimage Z.con.2.2).inter (T.normalCore_isClosed cT)) fun q => ⟨(Z.inn 1 q).2, fun g => by
      rw [← (Z.inn g q).1]; exact hT _ (Z.κ g q) (by rw [k_j]; exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))⟩) mo.1 (Subgroup.map_mono inf_le_left)
    (by rintro _ ⟨e, -, rfl⟩; exact Subgroup.le_normalizer_map Z.κ ⟨e, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩) (by_contra fun z => by
      obtain ⟨n, a, -, b, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero z (a := Z.κ (e ^ P.toSubgroup.index)) ⟨_, ⟨pow_mem e2 _, fun g => (hN _ ((k_con Z).comp (.prodMk_right _))
        (fun q => interior_subset (hP (P.isNormal'.conj_mem _ (P.toSubgroup.pow_index_mem e) g)) q trivial) (hx _ ⟨_, (sw.2.2.1 I i1).2.2.1 g, _, ⟨_, pow_mem e1 _, rfl⟩, by simp [e2], rfl⟩)).elim (hT _)⟩, rfl⟩
      rw [map_pow, ← pow_mul] at b
      exact inf _ (mul_ne_zero P.toSubgroup.index_ne_zero_of_finite a.ne') b) (fun k m => mo.2.2.1 k (Subgroup.map_mono inf_le_left m)) x
    (H.nd_of_relIndex_ne_zero (by rw [Subgroup.relIndex_eq_one.2 (Subgroup.map_mono (inf_le_right.trans T.normalCore_le))]; exact one_ne_zero) nd)
  exact mo.2.2.2 y h
end ProPGrothendieck.SO.F

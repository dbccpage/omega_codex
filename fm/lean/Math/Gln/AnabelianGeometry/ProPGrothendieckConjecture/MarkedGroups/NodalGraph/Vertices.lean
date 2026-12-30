import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.NormaliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.FullCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.LevelEdges
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.FundamentalGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions.K Topology Filter
open AbsoluteGrothendieck.LevelTreeComparison (Op cj HasFiniteNormaliserOrbit)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up PreAll IsOpenNormalInExtension MkAll IsQuotE)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups VertexStabiliser₂ E1 ExtensionNormaliser inc prj)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll Nod yG prV)
open ProPGrothendieck.SenTheoryCharts (Qb)
variable {p : ℕ} [Fact p.Prime] {Q Q' E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group Q'] [TopologicalSpace Q'] [IsTopologicalGroup Q'] {g n k : ℕ}
section
variable (φ : Q ≃* Q') (c1 : Continuous φ) (c2 : Continuous φ.symm)
abbrev lgG (G : CuspidalGraphOfGroups Q k n) : CuspidalGraphOfGroups Q' k n := ⟨G.r, fun v => (G.D v).map φ.toMonoidHom, G.vx, φ ∘ G.y, fun b => ⟨_, G.hy b, rfl⟩, φ ∘ G.t, G.gv, G.nv,
  fun v => φ.subgroupMap (G.D v) ∘ G.α v, fun v => φ.subgroupMap (G.D v) ∘ G.β v, fun v => φ.subgroupMap (G.D v) ∘ G.z v, G.ev⟩
include c1 c2
omit [IsTopologicalGroup Q] [IsTopologicalGroup Q'] in
theorem preAll_comp {α β : Fin g → Q} {x : Fin n → Q} (h : PreAll α β x) : PreAll (φ ∘ α) (φ ∘ β) (φ ∘ x) := by
  refine ⟨?_, fun P _ _ a b ξ e => ?_⟩
  · have := congrArg φ h.1
    simpa only [CuspedSurfaceGroupWeights.rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv, map_one] using this
  · obtain ⟨t, ⟨t1, t2, t3, t4⟩, u⟩ := h.2 P a b ξ e
    refine ⟨t.comp φ.symm.toMonoidHom, ⟨t1.comp_continuous c2, by simpa using t2, by simpa using t3, by simpa using t4⟩, fun s ⟨s1, s2, s3, s4⟩ => ?_⟩
    rw [← u (s.comp φ.toMonoidHom) ⟨s1.comp_continuous c1, s2, s3, s4⟩]
    ext z; simp
theorem strA_and_presAll_map_graph {G : CuspidalGraphOfGroups Q k n} {x : Fin n → Q} (h1 : HasHyperbolicVertexGroups G x) (h5 : PresAll G) : HasHyperbolicVertexGroups (lgG φ G) (φ ∘ x) ∧ PresAll (lgG φ G) := by
  let ψ := fun v => φ.subgroupMap (G.D v)
  have d1 : ∀ v, Continuous (ψ v) := fun v => (c1.comp continuous_subtype_val).subtype_mk _
  have d2 : ∀ v, Continuous (ψ v).symm := fun v => (c2.comp continuous_subtype_val).subtype_mk _
  refine ⟨⟨fun v => ⟨(Homeomorph.isClosedMap ⟨φ.toEquiv, c1, c2⟩) _ (h1.1 v).1, (h1.1 v).2.1, preAll_comp (ψ v) (d1 v) (d2 v) (h1.1 v).2.2.1,
    ?_⟩, fun e => ?_, fun j => φ.toMonoidHom.map_isConj (h1.2.2 j)⟩, fun P _ _ χ s l m => ?_⟩
  · have := cyc_map_eq_of_cyc_eq (MulEquiv.piCongrRight fun _ => ψ v) (continuous_pi fun i => (d1 v).comp (continuous_apply i)) (h1.1 v).2.2.2
    convert this using 2 <;> rfl
  · have := congrArg φ (h1.2.1 e)
    rwa [map_mul, map_mul, map_mul, map_inv, map_one] at this
  · obtain ⟨⟨t, q⟩, ⟨t1, t2, t3, t4⟩, u⟩ := h5 P (fun v => (χ v).comp (ψ v).toMonoidHom) s (fun v => (l v).comp_continuous (d1 v)) m
    refine ⟨(t.comp φ.symm.toMonoidHom, q), ⟨t1.comp_continuous c2, t2, fun v d => ?_, fun e => (congrArg t (φ.symm_apply_apply _)).trans (t4 e)⟩, fun ⟨t', q'⟩ ⟨s1, s2, s3, s4⟩ => ?_⟩
    · obtain ⟨d, rfl⟩ := (ψ v).surjective d
      exact (congrArg t (φ.symm_apply_apply _)).trans (t3 v d)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (u (t'.comp φ.toMonoidHom, q') ⟨s1.comp_continuous c1, s2, fun v d => s3 v (ψ v d), s4⟩)
      exact Prod.ext (MonoidHom.ext fun z => by simp) rfl
end
theorem Ml_eq_Iz_vertex (G : CuspidalGraphOfGroups Q k n) (v) : VertexEdgeMarkGroups G v = MarkInertiaGroups (yG G v) := by
  have k : ∀ (z : G.D v) y, z.1 = y → (Cyc z : Set (G.D v)) = Subtype.val ⁻¹' Cyc y := fun z y e => e ▸ lp_ind (G.D v).subtype .subtypeVal z
  refine congrArg (insert _) (Set.ext fun H => ⟨?_, ?_⟩)
  · rintro ⟨b, e, d, m, rfl⟩
    obtain ⟨c, h⟩ := (G.ev v).surjective ⟨b, e⟩
    obtain rfl : (G.ev v c).1 = b := congrArg Subtype.val h
    exact ⟨c, ⟨d, m⟩, (k _ _ (by rfl)).symm⟩
  · rintro ⟨c, d, rfl⟩
    exact ⟨_, (G.ev v c).2, d, d.2, k _ _ (by rfl)⟩
theorem Ml_map_eq_image_Iz (φ : Q ≃* Q') (c1 : Continuous φ) (c2 : Continuous φ.symm) (G : CuspidalGraphOfGroups Q k n) (v) : VertexEdgeMarkGroups (lgG φ G) v = (φ.subgroupMap (G.D v) '' ·) '' MarkInertiaGroups (yG G v) :=
  (Ml_eq_Iz_vertex (lgG φ G) v).trans ((congrArg MarkInertiaGroups (show yG (lgG φ G) v = φ.subgroupMap (G.D v) ∘ yG G v from rfl)).trans
    (image_markInertiaGroups _ ((c1.comp continuous_subtype_val).subtype_mk _) ((c2.comp continuous_subtype_val).subtype_mk _) (yG G v)).symm)
theorem eq_one_of_central_of_hyperbolicProfinite [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {a b : Fin g → Q} {x : Fin n → Q} (h : IsHyperbolicProfinitePresentation a b x) {s : Q} (c : ∀ u, s * u * s⁻¹ = u) : s = 1 := by
  by_contra o
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := s)) (Ne.symm o)
  obtain ⟨⟨F, _, _, _, _, _, _, q, hq⟩, -⟩ := ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds 2 Q U.toSubgroup U.isOpen
  have k : ∀ u u' : U.toSubgroup, (u' : Q) = s * u * s⁻¹ → q u' = q u := fun u u' e => congrArg q (Subtype.ext (e.trans (c _)))
  refine hU (show s ∈ U.toSubgroup from ?_) rfl
  obtain ⟨h3, h⟩ := h
  rcases n with _ | n
  · obtain rfl : x = ClosedSurfaceTowers.nil Q := funext fun c => c.elim0
    exact ProfiniteSurfaceLocalTheorem.faithfulActionStatement_holds₂ 2 Q g a b _ F q (by omega) h U.isOpen U.isNormal' hq s k
  · exact ProfiniteSurfaceGroupLocal.faithfulActionStatement_holds 2 Q g _ a b x _ F q (by omega) h3 h U.isOpen U.isNormal' hq s k
variable {Γ : Subgroup (padicAbsGaloisGroup p)} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}
  (hp : p ≠ 2) (o : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (c : Continuous π) (s : Function.Surjective π)
include hp o c s
theorem exists_level_graph_cusps_edges_cyclicTraceOnLevel {a b : Fin g → π.ker} {x : Fin n → π.ker} (h : IsHyperbolicProfinitePresentation a b x) (m : MkAll p π x) (w : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π) (w1 : n = 0 → CharacterOnH2FromWeights.W1E p π) : IsQuotE p π.ker.subtype π x g True ∨
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker (k + 1) n), Nod p π x g G ∧ ∀ N, IsOpenNormalInExtension p π N → ∃ L : LevelTreeComparison.Lv x N, Up p N L.q ∧ L.G.Cls L.y ∧ (∀ z, MaxCyc z → z ∉ Cusp L.y → (HasFiniteNormaliserOrbit π L.q z ↔ ∃ e, ConjCyc (L.G.c e) z)) ∧
      (∀ C, C ∈ L.cu ↔ ∃ i f, C = CyclicTraceOnLevel p N f (x i)) ∧ ∀ C, C ∈ L.ed ↔ ∃ i f, C = CyclicTraceOnLevel p N f (G.c i) := by
  obtain ⟨h3, h⟩ := h
  rcases n with _ | n
  · obtain rfl : x = NodalSurfaceGroup.nl _ := funext fun c => c.elim0
    have B : ClosedProfiniteNodalTheorem.IsClosedSurfaceGroupExtension₂ p π a b := ⟨o, c, s, by omega, h⟩
    rcases CharacterOnH2FromWeights.smoothXorCofinalNodes_holds p hp Γ E π g a b B w (w1 rfl) with e | e
    · exact .inl e.1
    obtain ⟨k, G, ⟨k0, nod⟩, can⟩ := WeakMarkings.nodalTheoremProfinite_holds₂ p hp Γ E π g a b B w (w1 rfl) e.1
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    refine .inr ⟨k, G, nod, fun N hN => ?_⟩
    obtain ⟨L, l, i, -⟩ := ((can N hN).2 _).2 ⟨0, 1, rfl⟩
    obtain ⟨-, l1, -, -, -, -, l2, -, l3⟩ := id l
    have : Fact (ClosedGroupLevels.HasFiniteProcyclicOrbit π N) := ⟨⟨L.F1, _, _, inferInstance, inferInstance, inferInstance, inferInstance, L.q, _, l1, (l2.2.1.1 i).1, (l3 _ (l2.2.1.1 i).1 (l2.2.1.1 i).2).2 ⟨i, conjCyc_refl _⟩⟩⟩
    refine ⟨L, l1, l2.2.1, l3, fun C => iff_of_false (fun u => u.elim fun j _ => (L.cb j).elim0) fun u => u.elim fun j _ => j.elim0, fun C => ?_⟩
    rw [((ClosedGroupLevels.levelTrees_holds₂ p hp Γ E π g 0 a b _ ⟨o, c, s, rfl, h3, h, WeakMarkings.NodalSurfaceGroups.chi_on_h2_open_of_weights_of_cofinal_nodes (WeakMarkings.nodeGivesChiOnH2_holds p) hp B w (w1 rfl) e.1, w⟩ N hN.1).2.2.1 L l).2.2.1]
    exact (can N hN).2 C
  have A : ProfiniteNodalTheorem.MarkedSurfaceExtensionHypotheses p π a b x := ⟨o, c, s, by omega, h3, h, m, w⟩
  obtain ⟨_ | k, G, nod, can, -⟩ := ProfiniteNodalTheorem.nodalTheoremWithLevels_holds p hp Γ E π g _ a b x A
  · exact .inl (ProfiniteNodalTheorem.edgelessGraphOfGroupsCase_holds p hp Γ E π g _ a b x G A nod).1
  refine .inr ⟨k, G, nod, fun N hN => ?_⟩
  obtain ⟨-, ⟨L, l⟩, u, -⟩ := LevelTreeComparison.levelTrees_holds p hp Γ E π g _ a b x A N hN.1
  obtain ⟨-, -, -, -, -, -, v1, v2, -⟩ := LevelTreeComparison.oneCuspOpenSubgroup_holds p hp Γ E π g _ a b x A N hN.1
  obtain ⟨-, l1, -, -, -, -, l2, -, l3⟩ := id l
  refine ⟨L, l1, l2.2.1, l3, fun C => ?_, fun C => by rw [(u L l).2.2.1]; exact (can N hN).2 C⟩
  simp only [(u L l).2.2.2, CyclicTraceOnLevel, conjSubgroup_procyclic]
  exact ⟨v2 C, fun ⟨i, f, e⟩ => e ▸ (v1 i f).1⟩
theorem exists_vertex_curve_nodalGraph {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} (h : Nod p π x g G) (v) : ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧
    SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p Set.univ (MarkInertiaGroups (yG G v)) fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e, ⇑σ = (π e).1 ∧ ∀ d, ((c d).1 : E) = e * d.1 * e⁻¹ := by
  obtain ⟨h1, -, -, -, h5, -, h7, -, h9, h0⟩ := h
  obtain ⟨a1, a2, a3, -⟩ := h1.1 v
  obtain ⟨b1, b2⟩ := h9 v
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p c
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 a1.isCompact
  have cl : IsClosed ((G.D v).map π.ker.subtype : Set E) := (a1.isCompact.image continuous_subtype_val).isClosed
  have : CompactSpace (VertexStabiliser₂ G v) := isCompact_iff_compactSpace.1 (IsClosed.isCompact (((E1 G).isClosed_of_isOpen h7).inter (by
    have : (ExtensionNormaliser π (G.D v) : Set E) = ⋂ d ∈ (G.D v).map π.ker.subtype, (fun e => e * d * e⁻¹) ⁻¹' (G.D v).map π.ker.subtype ∩ (fun e => e⁻¹ * d * e) ⁻¹' (G.D v).map π.ker.subtype := by
      ext e
      simp only [ExtensionNormaliser, SetLike.mem_coe, Subgroup.mem_normalizer_iff, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun h d a => ⟨(h d).1 a, (h _).2 (by simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using a)⟩, fun h d => ⟨fun a => (h d a).1, fun a => by
        simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using (h _ a).2⟩⟩
    exact this ▸ isClosed_biInter fun d _ => (cl.preimage (by fun_prop)).inter (cl.preimage (by fun_prop)))))
  have r : ((prj π (VertexStabiliser₂ G v)).range : Set (padicAbsGaloisGroup p)) = Subtype.val '' (π '' E1 G) := by
    rw [← Subgroup.coe_map, ← b1, prj, MonoidHom.range_comp, MonoidHom.range_comp, Subgroup.range_subtype]; rfl
  obtain ⟨k, fd, hk, Ω, _, _, _, M, C, θ, t, mc, H⟩ := exists_full_curve_group_with_inertia hp (r ▸ o.isOpenMap_subtype_val _ ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c s)).isOpenMap _ h7))
    ((continuous_subtype_val.comp (c.comp continuous_subtype_val)).subtype_mk _) ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    (fun a b e => by exact Subtype.ext (Subtype.ext (congrArg Subtype.val e :))) (MonoidHom.rangeRestrict_surjective _) (Subgroup.ext fun e => ⟨fun m => by
      obtain ⟨d, m, q⟩ := b2.le ⟨e.2, Subtype.ext (congrArg Subtype.val (MonoidHom.mem_ker.1 m) :)⟩
      exact ⟨⟨d, m⟩, Subtype.ext q⟩, by rintro ⟨d, rfl⟩; exact Subtype.ext (congrArg Subtype.val (MonoidHom.mem_ker.1 d.1.2) :)⟩) ⟨a2, a3⟩ (h0 v)
  refine ⟨k, fd, Ω, _, _, ‹_›, M, C, θ, t, mc, fun u σ c a ⟨e, e1, e2⟩ => H u σ c a ⟨⟨e, ?_⟩, e1, fun d => Subtype.ext (e2 d)⟩⟩
  obtain ⟨e', q⟩ := hk.le (show (π e).1 ∈ k.fixingSubgroup from fun z => (congrFun e1 z).symm.trans (σ.commutes z))
  let f : π.ker := ⟨e'.1 * e⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]; exact Subtype.ext q⟩
  have m := (h5 v v f fun d m => by
    obtain ⟨y, y1, y2⟩ := (Subgroup.mem_normalizer_iff.1 (inv_mem e'.2.2) d).1 ⟨d, m, rfl⟩
    convert (c ⟨y, y1⟩).2 using 1
    refine Subtype.ext (Eq.trans ?_ (e2 _).symm)
    rw [show ((⟨y, y1⟩ : G.D v).1 : E) = _ from y2]
    simp [f, mul_assoc]).2
  simpa using mul_mem (inv_mem (show e'.1 * e⁻¹ ∈ VertexStabiliser₂ G v from (inc G v ⟨f, m⟩).2)) e'.2
end ProPGrothendieck.MarkedSurfaceGroups

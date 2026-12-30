import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GraphsOfGroups.ImageOfGraph
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.EdgeGroupDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsExistence

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions.K
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
theorem cyc_subtype_eq_preimage {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {D : Subgroup F} (z : D) : (Cyc z : Set D) = Subtype.val ⁻¹' Cyc z.1 :=
  (Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image _).trans (congrArg (fun H : Subgroup F => Subtype.val ⁻¹' closure (H : Set F)) (D.subtype.map_zpowers z))
theorem isClosed_normalizer_of_isClosed {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {S : Set E} (h : IsClosed S) : IsClosed (Subgroup.normalizer S : Set E) := by
  have : (Subgroup.normalizer S : Set E) = ⋂ s ∈ S, (fun e => e * s * e⁻¹) ⁻¹' S ∩ (fun e => e⁻¹ * s * e) ⁻¹' S := by
    ext e
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h d a => ⟨(h d).1 a, (h _).2 (by simpa [mul_assoc] using a)⟩, fun h d => ⟨fun a => (h d a).1, fun a => by simpa [mul_assoc] using (h _ a).2⟩⟩
  rw [this]
  exact isClosed_biInter fun d _ => (h.preimage (by fun_prop)).inter (h.preimage (by fun_prop))
variable {p : ℕ} [Fact p.Prime]
theorem proP_subgroup₂ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F] (h : ProP p F) (D : Subgroup F) : ProP p D := fun N o _ => by
  obtain ⟨W, hW, e⟩ := isOpen_induced_iff.1 o
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW (e.ge N.one_mem)
  obtain ⟨n, he⟩ := h U.toSubgroup U.isOpen inferInstance
  exact exists_eq_pow_of_dvd_prime_pow (e := n) Fact.out (he ▸ (Subgroup.index_dvd_of_le (H := U.toSubgroup.subgroupOf D) fun d m => e.le (hU m)).trans (Subgroup.relIndex_dvd_index_of_normal _ _))
section
variable {Q E E' : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E'] {Γ : Subgroup (padicAbsGaloisGroup p)} {π : E' →* Γ} {φ : Q ≃* π.ker} {m : E →* E'} {κ : E →* MulAut Q}
  (c1 : Continuous φ) (c2 : Continuous φ.symm) (hk : ∀ e q, (φ (κ e q) : E') = m e * φ q * (m e)⁻¹)
include c1 c2 hk
theorem Fo_iff_FinO (c3 : Continuous m) (ms : Function.Surjective m) {z : Q} (hz : MaxCyc z) : HasFiniteOrbitUnder κ Set.univ z ↔ MarkedGraphOfGroups.HasFiniteConjClassOrbit π (φ z) := by
  classical
  have : CompactSpace π.ker := ⟨φ.surjective.range_eq ▸ isCompact_range c1⟩
  let k : E →* MulAut π.ker := MulAut.conjNormal.comp m
  have kc : ∀ e, Continuous (k e) := fun e => continuous_induced_rng.2 (show Continuous fun y : π.ker => m e * y * (m e)⁻¹ by fun_prop)
  have ke : ∀ e q, k e (φ q) = φ (κ e q) := fun e q => Subtype.ext (hk e q).symm
  have hc := maxCyc_map_mulEquiv φ c1 c2 hz
  refine ⟨fun ⟨U, hU⟩ => ?_, fun ⟨S, hS⟩ => ?_⟩
  · have : Finite (E ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
    have := Fintype.ofFinite (E ⧸ U.toSubgroup)
    refine ⟨Finset.univ.image fun w : E ⧸ U.toSubgroup => k w.out (φ z), ms.forall.2 fun γ c e => ?_⟩
    obtain rfl : c = k γ (φ z) := Subtype.ext e
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup γ
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (γ : E ⧸ U.toSubgroup)), ?_⟩
    rw [hu, map_mul]
    obtain ⟨q, hq⟩ := hU u u.2 trivial
    have a := map_mem_cyc_map₄ φ c1 hq
    rw [← ke, map_mul, map_mul, map_inv] at a
    exact conjCyc_of_conjCyc_of_conjCyc (conjCyc_map_mulEquiv (k γ) (kc γ) ⟨_, le_antisymm (cyc_le_cyc_of_mem₄ a) ((maxCyc_map_mulEquiv (k u) (kc u) (by simpa using kc u⁻¹) hc).2 _ (cyc_le_cyc_of_mem₄ a))⟩) (conjCyc_refl _)
  · obtain ⟨U, hU⟩ := exists_openSubgroup_mem_cyclic_conj k kc _ (continuous_induced_rng.2 (show Continuous fun a : E => m a * φ z * (m a)⁻¹ by fun_prop)) hc S fun γ => hS (m γ) _ rfl
    refine ⟨U, fun a ha _ => (hU a ha).elim fun q hq => ⟨φ.symm q, ?_⟩⟩
    simpa [ke] using map_mem_cyc_map₄ φ.symm c2 hq
omit [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] in
theorem exists_vertex_curve_graphOfGroupsMap [CompactSpace E'] [TotallyDisconnectedSpace E'] {r : E → padicAbsGaloisGroup p} (mr : ∀ e, (π (m e)).1 = r e) (hp : p ≠ 2) (go : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (πc : Continuous π)
    (πs : Function.Surjective π) (hP : ProP p π.ker) {l n} {G : CuspidalGraphOfGroups π.ker l n} {x} (st : G.Str p x) (rg : G.Rig) (o : IsOpen (MarkedGraphOfGroups.E1 G : Set E')) (v)
    (ev : (MarkedGraphOfGroups.VertexStabiliser₂ G v).map π = (MarkedGraphOfGroups.E1 G).map π ∧ MarkedGraphOfGroups.VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) {C : MarkedGraphOfGroups.Cvs G} {ε h} (he : CurveSurfaceGroup.Eps p ε) (hC : MarkedGraphOfGroups.HasCurveVertexStabilisers C ε h) :
    ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧ SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (VertexEdgeMarkGroups (graphOfGroupsMap φ.symm G) v) fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e, ⇑σ = r e ∧ ∀ d, (c d).1 = κ e d := by
  have : CompactSpace π.ker := ⟨φ.surjective.range_eq ▸ isCompact_range c1⟩
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 (st.1 v).1.isCompact
  have : CompactSpace (MarkedGraphOfGroups.VertexStabiliser₂ G v) := isCompact_iff_compactSpace.1 (((MarkedGraphOfGroups.E1 G).isClosed_of_isOpen o).inter
    (isClosed_normalizer_of_isClosed ((st.1 v).1.isCompact.image continuous_subtype_val).isClosed)).isCompact
  let ρ := MarkedGraphOfGroups.prj π (MarkedGraphOfGroups.VertexStabiliser₂ G v)
  have ρc : Continuous ρ := continuous_subtype_val.comp (πc.comp continuous_subtype_val)
  have : ρ.range.FiniteIndex := ⟨by
    have := Γ.quotient_finite_of_isOpen go
    have := (MarkedGraphOfGroups.E1 G).quotient_finite_of_isOpen o
    rw [show ρ.range = ((MarkedGraphOfGroups.VertexStabiliser₂ G v).map π).map Γ.subtype from (MonoidHom.range_comp _ _).trans (by rw [MonoidHom.range_comp, Subgroup.range_subtype]), ev.1, Subgroup.index_map_subtype]
    exact mul_ne_zero (ne_zero_of_dvd_ne_zero Subgroup.index_ne_zero_of_finite (Subgroup.index_map_dvd _ πs)) Subgroup.index_ne_zero_of_finite⟩
  have cl : IsClosed (ρ.range : Set (padicAbsGaloisGroup p)) := (isCompact_range ρc).isClosed
  obtain ⟨k, ek⟩ : ∃ k : IntermediateField ℚ_[p] (Qb p), k.fixingSubgroup = ρ.range := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨_, cl⟩⟩
  have fd := (InfiniteGalois.isOpen_iff_finite k).1 (by rw [ek]; exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ cl)
  let ψ : G.D v ≃* (graphOfGroupsMap φ.symm G).D v := φ.symm.subgroupMap (G.D v)
  have d1 : Continuous ψ := (c2.comp continuous_subtype_val).subtype_mk _
  have d2 : Continuous ψ.symm := (c1.comp continuous_subtype_val).subtype_mk _
  have cy : ∀ y : G.D v, ψ '' Cyc y = Subtype.val ⁻¹' Cyc (φ.symm y) := fun y => Eq.trans (Set.Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact map_mem_cyc_map₄ _ d1 hz)
    fun z hz => ⟨ψ.symm z, by simpa using map_mem_cyc_map₄ _ d2 hz, by simp⟩) (cyc_subtype_eq_preimage (ψ y))
  refine ⟨k, fd, ?_⟩
  convert puncturedFundamentalGroup_TC_holds p {p} _ _ k _ k _ ψ (.refl _) (.refl _) _ _ _ d1 (fun _ => rfl) ?_ (vertex_curve_marked_by_conj_cyc (MarkedGraphOfGroups.inc G v) (ρ.codRestrict _ fun e => ek.ge ⟨e, rfl⟩) fd hp (proP_subgroup₂ hP _) (ρc.subtype_mk _)
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) (fun a b e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))) (fun s => (ek.le s.2).imp fun _ => Subtype.ext)
    (Subgroup.ext fun e => ⟨fun a => ?_, ?_⟩) (st.1 v).2.1 (G.ev v) he (hC v)) using 1
  · rw [Set.image_insert_eq, Set.image_singleton, map_one]
    refine congrArg _ (Set.ext fun S => ⟨?_, ?_⟩)
    · rintro ⟨b, e, _, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨b, e⟩, ⟨d, hd⟩, rfl⟩, (cy _).trans (by rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv]; rfl)⟩
    · rintro ⟨_, ⟨b, d, rfl⟩, rfl⟩
      exact ⟨b.1, b.2, _, ⟨d, d.2, rfl⟩, (cy _).trans (by rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv]; rfl)⟩
  · rintro σ σ' c h ⟨e, a, b⟩
    have q : ∀ d : G.D v, (((ψ.symm (c (ψ d))).1 : π.ker) : E') = m e * d.1 * (m e)⁻¹ := fun d => by
      have := hk e (ψ d)
      rw [← b, show φ (ψ d) = d from φ.apply_symm_apply _] at this
      exact this
    obtain ⟨γ, hγ⟩ := ek.le (show r e ∈ k.fixingSubgroup from (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => (congrFun a y).symm.trans (σ'.commutes ⟨y, hy⟩))
    let f : π.ker := ⟨γ * (m e)⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]; exact Subtype.ext (hγ.trans (mr e).symm)⟩
    have fD := (rg.1 v v f fun d hd => by
      obtain ⟨d', a1, a2⟩ := (γ.2.2 (γ.1⁻¹ * d * γ)).2 ⟨d, hd, by simp [mul_assoc]⟩
      convert (ψ.symm (c (ψ ⟨d', a1⟩))).2 using 1
      refine Subtype.ext (Eq.trans ?_ (q _).symm)
      rw [show (d' : E') = _ from a2]
      simp [f, mul_assoc]).2
    refine ⟨⟨m e, ?_⟩, (funext h).trans (a.trans (congrArg _ (mr e).symm)), fun d => Subtype.ext (q d)⟩
    simpa using show (γ.1 * (m e)⁻¹)⁻¹ * γ ∈ MarkedGraphOfGroups.VertexStabiliser₂ G v from ((MarkedGraphOfGroups.inc G v ⟨f, fD⟩)⁻¹ * γ).2
  · obtain ⟨d, a1, a2⟩ := ev.2.le ⟨e.2, Subtype.ext (congrArg Subtype.val a :)⟩
    exact ⟨⟨d, a1⟩, Subtype.ext a2⟩
  · rintro ⟨d, rfl⟩
    exact Subtype.ext (congrArg Subtype.val d.1.2 :)
end
theorem localMarkedGraph_holds : LocalMarkedGraph := by
  intro p _ Q E _ _ _ _ _ _ _ _ _ _ _ _ j κ r hp jc ji rc ro rj inn ker g n a b y ⟨hP, ty⟩ w mp h0
  obtain ⟨Γ, E', _, _, _, _, _, _, π, φ, m, c1, c2, c3, ms, mr, hk, go, πc, πs, we⟩ := exists_quotient_by_central_inertia (ty.elim (fun h => (NodalSurfaceGroup.nodal_malnormality p Q g _ _ hP (isProPSurfaceGroup_surfaceSystem_top h.2)).2.2.2)
    fun h _ => MarkedGraphOfGroups.as_center hp hP h) jc ji rc ro (fun e q => ⟨inn e q, DFunLike.congr_fun rj q⟩) ker w
  obtain ⟨ε, he⟩ := SenTheoryCharts.exists_compatible_primitiveRoots_prime_pow p
  have pP := MarkedGraphOfGroups.proP_of_continuous_mulEquiv₂ c1 hP
  obtain ⟨l, G, gd, rg, no, o, ev, C, h, hC⟩ : ∃ (l : ℕ) (G : CuspidalGraphOfGroups π.ker l n), G.Good p (φ ∘ y) g ∧ G.Rig ∧ MarkedGraphOfGroups.Nodes π (φ ∘ y) G.c ∧ IsOpen (MarkedGraphOfGroups.E1 G : Set E') ∧
      (∀ v, (MarkedGraphOfGroups.VertexStabiliser₂ G v).map π = (MarkedGraphOfGroups.E1 G).map π ∧ MarkedGraphOfGroups.VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧ ∃ (C : MarkedGraphOfGroups.Cvs G) (h : _), MarkedGraphOfGroups.HasCurveVertexStabilisers C ε h := by
    rcases ty with ⟨rfl, s⟩ | s
    · obtain ⟨h2, z, hz, fo⟩ := h0 rfl
      obtain ⟨l, G, -, a1, a2, a3, -, a4, -, a5⟩ := NodalSurfaceGroup.nodalTheoremClosed_holds p hp Γ E' π g _ _ ε ⟨go, πc, πs, pP, isProPSurfaceGroup_surfaceSystem_top (sf_comp_mulEquiv φ c1 c2 s), ms.forall.2 fun e => by
        rw [MarkedGraphOfGroups.chE, mr]
        exact actsOnSecondHomologyBy_of_mulEquiv φ c1 (fun _ => rfl) (fun _ => rfl) (fun q => Subtype.ext (hk e q).symm) (h2 e), we⟩ ⟨_, maxCyc_map_mulEquiv φ c1 c2 hz, (Fo_iff_FinO c1 c2 hk c3 ms hz).1 fo⟩ he
      rw [Subsingleton.elim (φ ∘ y) Fin.elim0]
      exact ⟨l, G, a1, a2, a3, a4, a5⟩
    · obtain ⟨l, G, a1, a2, a3, a4, -, a5, a6, -⟩ := MarkedGraphOfGroups.nodeGivesBranchPoint_holds₂ p hp Γ E' π g n _ _ _ ε ⟨go, πc, πs, pP, MarkedGraphOfGroups.marked_system_map_homeomorphic_iso φ c1 c2 s, fun c => by
        obtain ⟨-, -, ⟨u, cu, u1, -⟩, -⟩ := mp 1 c
        refine ⟨φ.toMonoidHom.comp u, c1.comp cu, congrArg φ u1, ms.forall.2 fun e => ?_⟩
        obtain ⟨t, x, k1, k2⟩ := mp e c
        refine ⟨φ t, (hk e _).symm.trans ?_⟩
        rw [k2, MarkedGraphOfGroups.padicPower_unique k1 ⟨u, cu, u1, rfl⟩, mr, map_mul, map_mul, map_inv]; rfl, we⟩ he
      exact ⟨l, G, a1, a2, a3, a4, a5, a6⟩
  refine ⟨l, graphOfGroupsMap φ.symm G, ?_, fun z hz c => ?_, fun v => exists_vertex_curve_graphOfGroupsMap c1 c2 hk mr hp go πc πs pP gd.1 rg o v (ev v) he hC⟩
  · convert good_graphOfGroupsMap φ.symm G c2 c1 gd using 1
    exact funext fun i => (φ.symm_apply_apply _).symm
  · rw [Fo_iff_FinO c1 c2 hk c3 ms hz, no _ (maxCyc_map_mulEquiv φ c1 c2 hz) fun ⟨i, t, k⟩ => c ⟨i, φ.symm t, by simpa using map_mem_cyc_map₄ φ.symm c2 k⟩]
    refine exists_congr fun i => ⟨fun k => ?_, fun k => ?_⟩
    · have := conjCyc_map_mulEquiv φ.symm c2 k
      rwa [φ.symm_apply_apply] at this
    · have := conjCyc_map_mulEquiv φ c1 (c := φ.symm (G.c i)) k
      rwa [φ.apply_symm_apply] at this
end ProPGrothendieck.MarkedSurfaceGroups

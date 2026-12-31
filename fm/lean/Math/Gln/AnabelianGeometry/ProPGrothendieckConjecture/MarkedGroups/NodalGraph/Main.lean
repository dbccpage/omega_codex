import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.NodalGraph.Vertices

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
theorem nodalCurveReduction_holds₄ : LocalGraphExists := by
  intro p _ Q E _ _ _ _ _ _ _ _ _ _ _ _ j κ r hp cj ij cr ro rj inn ker g n a b x pa ma w w1
  replace rj : ∀ q, r (j q) = 1 := DFunLike.congr_fun rj
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun s => ij (by simp [inn])
  have id := (cj.isClosedEmbedding ij).isInducing
  have k1 : ∀ e, Continuous (κ e) := fun e => id.continuous_iff.2 ((show Continuous fun q => e * j q * e⁻¹ by fun_prop).congr fun q => (inn e q).symm)
  have k2 : ∀ q, Continuous fun e => κ e q := fun q => id.continuous_iff.2 ((show Continuous fun e : E => e * j q * e⁻¹ by fun_prop).congr fun e => (inn e q).symm)
  let K := (κ.prod r).ker
  let m := QuotientGroup.mk' K
  have hm : ∀ e, m e = 1 ↔ κ e = 1 ∧ r e = 1 := fun e => (QuotientGroup.eq_one_iff e).trans Prod.ext_iff
  let π : E ⧸ K →* r.range := QuotientGroup.lift K r.rangeRestrict fun _ h => Subtype.ext (congrArg Prod.snd h)
  have oq := QuotientGroup.isOpenQuotientMap_mk (N := K)
  have cπ : Continuous π := oq.continuous_comp_iff.1 (cr.subtype_mk _)
  have sπ : Function.Surjective π := fun ⟨_, e, h⟩ => ⟨m e, Subtype.ext h⟩
  let F : E ⧸ K → (Q → Q) × padicAbsGaloisGroup p := fun x => ((QuotientGroup.kerLift (κ.prod r) x).1, (QuotientGroup.kerLift (κ.prod r) x).2)
  have cF : Continuous F := oq.continuous_comp_iff.1 ((continuous_pi k2).prodMk cr)
  have iF : Function.Injective F := fun x y e => QuotientGroup.kerLift_injective _ (Prod.ext (DFunLike.coe_injective (congrArg Prod.fst e)) (congrArg Prod.snd e :))
  have t2 : T2Space (E ⧸ K) := .of_injective_continuous iF cF
  have td : TotallyDisconnectedSpace (E ⧸ K) := ⟨isTotallyDisconnected_of_image cF.continuousOn iF (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let φ : Q ≃* π.ker := .ofBijective ((m.comp j).codRestrict _ fun q => Subtype.ext (rj q)) ⟨(injective_iff_map_eq_one _).2 fun q h =>
    eq_one_of_central_of_hyperbolicProfinite pa (DFunLike.congr_fun ((kj q).symm.trans ((hm _).1 (congrArg Subtype.val h)).1)), by
      rintro ⟨⟨e⟩, he⟩
      have h : r e = 1 := congrArg Subtype.val he
      obtain ⟨q, hq⟩ := ker e h
      exact ⟨q, Subtype.ext (QuotientGroup.eq.2 (Prod.ext (show κ _ = 1 by simp [kj, hq]) (show r _ = 1 by simp [h, rj])))⟩⟩
  have h1 : Continuous φ := (oq.continuous.comp cj).subtype_mk _
  have h2 : Continuous φ.symm := h1.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv)
  have hc : ∀ e q, (φ (κ e q) : E ⧸ K) = m e * φ q * (m e)⁻¹ := fun e q => congrArg m (inn e q)
  have hd : ∀ e q, MulAut.conjNormal (m e) (φ q) = φ (κ e q) := fun e q => Subtype.ext (hc e q).symm
  have hr : ∀ e, (π (m e)).1 = r e := fun _ => rfl
  have ms : Function.Surjective m := oq.surjective
  have om : IsOpenMap m := oq.isOpenMap
  clear_value φ π m
  have px : φ.symm ∘ φ ∘ x = x := funext fun i => φ.symm_apply_apply _
  refine (exists_level_graph_cusps_edges_cyclicTraceOnLevel hp ro cπ sπ ⟨pa.1, preAll_comp φ h1 h2 pa.2⟩ (ms.forall.2 fun e i => ?_) (crossedProduct_WE_of_Wg π φ m _ r h1 h2 om hr hc w) fun n0 => ?_).imp (fun h => ?_) fun ⟨k, G, nod, h⟩ => ?_
  · obtain ⟨f, y, a1, a2⟩ := ma e i
    refine ⟨φ f, fun N _ o l u => ?_⟩
    have := a2 ⟨⟨N.comap φ.toMonoidHom, o.preimage h1⟩, Subgroup.normal_comap _⟩ l fun ζ z => (DFunLike.congr_fun (hr e) ζ).symm.trans (u ζ (N.index_comap_of_surjective (f := φ.toMonoidHom) φ.surjective ▸ z))
    rw [Function.comp_apply, hd, ← ij (a1.trans (inn e _).symm), ← map_pow, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    exact this
  · obtain ⟨ψ, a1, a2, a3⟩ := w1 n0
    obtain ⟨T, sT, oT, uT⟩ := mem_nhds_iff.1 (map_one m ▸ om.image_mem_nhds a3)
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oT uT
    refine ⟨⊤, fun u => ψ (φ.symm u), N.toSubgroup, isOpen_univ, N.isOpen, fun z => a2 (funext fun q => by simpa using congrFun z ⟨φ q, trivial⟩),
      ⟨a1.1.comp (h2.comp continuous_subtype_val), fun u v => (congrArg ψ (map_mul φ.symm u.1 v.1)).trans (a1.2.2 _ trivial _ trivial)⟩, fun e he u y hy => ⟨trivial, ?_⟩⟩
    obtain ⟨t, ht, rfl⟩ := sT (hN he)
    rw [hr]
    exact (congrArg ψ (φ.symm_apply_eq.2 (Subtype.ext (by rw [hc, hy]; simp)))).trans (ht trivial (φ.symm u))
  · have : CompactSpace π.ker := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p cπ
    obtain ⟨k, fd, -, h⟩ := exists_full_curve_group_with_inertia hp ro cπ continuous_subtype_val Subtype.val_injective sπ π.ker.range_subtype.symm ⟨pa.1, preAll_comp φ h1 h2 pa.2⟩ h
    refine ⟨k, fd, ?_⟩
    rw [← px, ← image_markInertiaGroups φ.symm h2 h1]
    refine puncturedFundamentalGroup_TC_holds p _ _ Q k _ k _ φ.symm (.refl _) (.refl _) _ _ _ h2 (fun _ => rfl) ?_ h
    rintro σ σ' _ h ⟨e, -, he, rfl⟩
    exact ⟨m e, (funext h).trans (hr e ▸ he), fun q => by simpa using hc e (φ.symm q)⟩
  obtain ⟨g1, g2⟩ := strA_and_presAll_map_graph φ.symm h2 h1 nod.1 nod.2.2.2.1
  refine ⟨k, lgG φ.symm G, px ▸ g1, nod.2.2.1, g2, fun N C o => ?_, fun v => ?_⟩
  · have mN : ∀ u, φ u ∈ N.comap φ.symm.toMonoidHom ↔ u ∈ N := fun u => by simp
    have nm : IsOpenNormalInExtension p π (N.comap φ.symm.toMonoidHom) := ⟨o.1.preimage h2, ms.forall.2 fun e => φ.surjective.forall.2 fun u a => by
      rw [hd, mN]; exact o.2 _ (k1 e) u ((mN u).1 a)⟩
    obtain ⟨L, l1, l2, l3, l4, l5⟩ := h _ nm
    obtain ⟨q, q1, q2⟩ := lp_up φ h1 h2 mN l1
    have t1 : ∀ D, C = lpP q D ↔ C.map φ.toMonoidHom = L.pre D := fun D => by
      rw [← (Subgroup.map_injective (f := φ.toMonoidHom) φ.injective).eq_iff, lp_pre φ (.refl _) mN q2]
      exact iff_of_eq (congrArg (_ = lpP L.q ·) (Subgroup.map_id D))
    have t2 : ∀ z, (∃ f, C.map φ.toMonoidHom = CyclicTraceOnLevel p (N.comap φ.symm.toMonoidHom) f (φ z)) ↔ ∃ f, C = CyclicTraceOnLevel p N f z := fun z => φ.surjective.exists.trans (exists_congr fun f => by
      rw [← map_cyclicTraceOnLevel φ h1 h2 mN, (Subgroup.map_injective (f := φ.toMonoidHom) φ.injective).eq_iff])
    have := level_edge_iff κ k1 k2 o q1 l2.1 (fun z a b => Iff.trans (exists_congr fun S => ⟨fun u => ms.forall.2 fun e _ s t s1 s2 => ?_, fun u e s t s1 s2 => ?_⟩) (l3 z a b)) C
    · simp only [t1] at this
      refine Iff.trans (and_congr_right' (and_congr_left' ?_)) (this.trans ((l5 _).trans (exists_congr fun i => ?_)))
      · rw [show (∃ _ _, _) ↔ _ from (l4 _).trans (exists_congr fun i => t2 (x i))]
        simp
      · rw [← t2]
        exact iff_of_eq (congrArg (fun z => ∃ f, _ = CyclicTraceOnLevel p _ f z) (φ.apply_symm_apply _).symm)
    · have e1 := q2 ⟨_, s.2⟩ s (φ.apply_symm_apply _).symm
      rw [q2 ⟨_, t.2⟩ t (φ.apply_symm_apply _).symm]
      exact u e _ _ (e1.symm.trans s1) (φ.symm_apply_eq.2 (by rw [s2, ← hd]; simp))
    · rw [← q2 t ⟨_, (mN _).2 t.2⟩ rfl]
      exact u (m e) (NodalCurveGraphOfGroups.mem_normalizer_of_normal nm _) ⟨_, (mN _).2 s.2⟩ _ ((q2 s _ rfl).trans s1) (by rw [hd, ← s2])
  · obtain ⟨k, fd, h⟩ := exists_vertex_curve_nodalGraph hp ro cπ sπ nod v
    have d1 : Continuous (φ.symm.subgroupMap (G.D v)) := (h2.comp continuous_subtype_val).subtype_mk _
    refine ⟨k, fd, ?_⟩
    refine (congrArg (SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p Set.univ · _) (Ml_map_eq_image_Iz φ.symm h2 h1 G v)).mpr (puncturedFundamentalGroup_TC_holds p _ _ _ k _ k _ _ (.refl _) (.refl _) _ _ _ d1 (fun _ => rfl) ?_ h)
    rintro σ σ' c h ⟨e, he, u⟩
    refine ⟨m e, (funext h).trans (hr e ▸ he), fun d => ?_⟩
    have := hc e (φ.symm d)
    rw [φ.apply_symm_apply] at this
    exact (congrArg (fun z => (φ z : E ⧸ K)) (u _)).trans this
end ProPGrothendieck.MarkedSurfaceGroups

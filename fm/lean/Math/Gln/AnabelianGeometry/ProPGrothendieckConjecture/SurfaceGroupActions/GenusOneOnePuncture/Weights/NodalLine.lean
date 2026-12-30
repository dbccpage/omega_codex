import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.FundamentalGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TreeAndVertexCurves
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.SurfaceGroupHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionConsequences.Section

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
section
variable {F Q : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
omit [IsTopologicalGroup Q] in
theorem map_mem_of_mem_topologicalClosure_pair (f : F →* Q) (hf : Continuous f) (a b : F) {D : Subgroup Q} (hD : IsClosed (D : Set Q)) (ha : f a ∈ D) (hb : f b ∈ D) :
    ∀ d ∈ (Subgroup.closure {a, b}).topologicalClosure, f d ∈ D :=
  Subgroup.topologicalClosure_minimal (t := D.comap f) _ ((Subgroup.closure_le _).2 (Set.insert_subset ha (Set.singleton_subset_iff.2 hb))) (hD.preimage hf)
theorem mem_topologicalClosure_closure_pair (a b : F) : a ∈ (Subgroup.closure {a, b}).topologicalClosure ∧ b ∈ (Subgroup.closure {a, b}).topologicalClosure :=
  ⟨Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inl rfl)), Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inr rfl))⟩
theorem map_mem_topologicalClosure_closure_pair (f : F ≃* Q) (hf : Continuous f) (a b : F) :
    ∀ d ∈ (Subgroup.closure {a, b}).topologicalClosure, f d ∈ (Subgroup.closure {f a, f b}).topologicalClosure :=
  map_mem_of_mem_topologicalClosure_pair f.toMonoidHom hf a b (Subgroup.isClosed_topologicalClosure _) (mem_topologicalClosure_closure_pair _ _).1 (mem_topologicalClosure_closure_pair _ _).2
theorem nd_map_of_intertwining (f : F ≃* Q) (hf : Continuous f) (hf' : Continuous f.symm) {x : F} {S : Set (MulAut F)} {S' : Set (MulAut Q)}
    (h : ∀ e' ∈ S', ∃ e ∈ S, ∀ y, e' (f y) = f (e y)) : IsOneLoop x S → IsOneLoop (f x) S' := by
  rintro ⟨y, t, h1, h2⟩
  obtain ⟨h2, h3⟩ := h2 _ rfl
  refine ⟨f y, f t, eq_top_iff.2 fun q _ => by simpa using map_mem_topologicalClosure_closure_pair f hf y t (f.symm q) (h1 ▸ trivial), ?_⟩
  rintro _ rfl
  refine ⟨by simpa using map_mem_topologicalClosure_closure_pair f hf _ _ _ h2, fun e' he hx d hd => ?_⟩
  obtain ⟨e, hS, he⟩ := h e' he
  simpa [← he] using map_mem_topologicalClosure_closure_pair f hf _ _ _ (h3 e hS (by simpa [he] using map_mem_cyc_map₄ _ hf' hx) (f.symm d) (by simpa using map_mem_topologicalClosure_closure_pair _ hf' _ _ _ hd))
theorem graph_trivial_of_cnt_one {p k : ℕ} {x : Fin 1 → F} (G : CuspidalGraphOfGroups F k 1) (hS : G.Str p x) (hC : G.Cnt 1) (hk : 0 < k) : G.r = 0 ∧ k = 1 ∧ ∀ v, G.gv v = 0 := by
  have h1 : ∑ v, G.nv v = 2 * k + 1 := by
    have := Fintype.card_congr ((Equiv.sigmaCongrRight G.ev).trans (Equiv.sigmaFiberEquiv G.vx))
    simpa [mul_comm] using this
  have h2 : ∑ _v : Fin (G.r + 1), 3 ≤ ∑ v, (2 * G.gv v + G.nv v) := Finset.sum_le_sum fun v _ => (hS.1 v).2.1.2.1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  unfold CuspidalGraphOfGroups.Cnt at hC
  exact ⟨by omega, by omega, fun v => Finset.sum_eq_zero_iff.1 (by omega) v (Finset.mem_univ v)⟩
variable {p : ℕ} [Fact p.Prime] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
theorem mem_of_forall_zmod_character_trivial (hP : ProP p F) (H : Subgroup F) (hH : IsClosed (H : Set F))
    (h : ∀ μ : F →* Multiplicative (ZMod p), IsLocallyConstant μ → (∀ d ∈ H, μ d = 1) → μ = 1) (y : F) : y ∈ H := by
  by_contra hy
  obtain ⟨m, hm, ⟨z, hz⟩, h0⟩ := CuspedSurfaceGroupWeights.SharpEdgeCount.frattini_exists_hom_zmod_vanishing_on_closed_proper p hP H hH hy
  exact hz (DFunLike.congr_fun (h (MonoidHom.mk' m hm.2) hm.1 h0) z)
theorem nd_of_rig_of_natBy {k : ℕ} {x : Fin 1 → F} (G : CuspidalGraphOfGroups F k 1) (hP : ProP p F) (hG : G.Good p x 1) (hR : G.Rig) (hk : 0 < k) (hw : G.y (.inr 0) ≠ 1)
    {S : Set (MulAut F)} (hN : ∀ e ∈ S, ∃ u I, G.NatBy p G e u I) : IsOneLoop (G.y (.inr 0)) S := by
  obtain ⟨hS, -, -, hC, hp, -⟩ := hG
  obtain ⟨r0, rfl, g0⟩ := graph_trivial_of_cnt_one G hS hC hk
  have hv : ∀ v w : Fin (G.r + 1), v = w := fun v w => Fin.ext (by omega)
  have hy : ∀ b v, G.y b ∈ G.D v := fun b v => hv (G.vx b) v ▸ G.hy b
  have ht : G.t 0 * G.y (.inl (0, false)) * (G.t 0)⁻¹ = (G.y (.inl (0, true)))⁻¹ := eq_inv_of_mul_eq_one_left (hS.2.1 0)
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have zp := CuspedSurfaceGroupWeights.CuspGroups₂.grp_zmod_pgroup p
  have hD : ∀ v (H : Subgroup F), IsClosed (H : Set F) → G.y (.inl (0, false)) ∈ H → G.t 0 * G.y (.inl (0, false)) * (G.t 0)⁻¹ ∈ H → G.D v ≤ H := by
    intro v H hH y0 y1 d hd
    obtain ⟨hc, hm, hz⟩ := hS.1 v
    have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 hc.isCompact
    refine mem_of_forall_zmod_character_trivial (InertiaProjectiveLifting.SectionConsequences.proP_ind p (G.D v).subtype Topology.IsInducing.subtypeVal hP) (H.subgroupOf (G.D v)) (hH.preimage continuous_subtype_val) (fun μ m1 m2 => ?_) ⟨d, hd⟩
    have z1 : ∀ j, j ≠ (G.ev v).symm ⟨.inr 0, hv _ _⟩ → μ (G.z v j) = 1 := fun j hj => by
      obtain ⟨d, hd, e⟩ := hz j
      have yH : G.y (G.ev v j).1 ∈ H := by
        rcases hb : (G.ev v j).1 with ⟨i, s⟩ | i <;> obtain rfl := Subsingleton.elim i 0
        · cases s
          exacts [y0, inv_mem_iff.1 (ht ▸ y1)]
        · exact (hj ((G.ev v).eq_symm_apply.2 (Subtype.ext hb))).elim
      obtain ⟨w, w1, w2⟩ := cyc_le_of_isClosed_of_mem (D := μ.ker.map (G.D v).subtype) (hc.isClosedEmbedding_subtypeVal.isClosedMap _ (m1.isClosed_fiber 1))
        ⟨⟨d, hd⟩ * ⟨_, hy _ v⟩ * (⟨d, hd⟩ : G.D v)⁻¹, μ.normal_ker.conj_mem _ (m2 _ yH) _, rfl⟩ (e ▸ self_mem_cyc₇ _)
      exact (Subtype.ext w2 : w = G.z v j) ▸ w1
    have em : ∀ i : Fin (G.gv v), False := fun i => by have := i.2; have := g0 v; omega
    have z2 := congrArg μ hm.2.2.1
    simp only [CuspedSurfaceGroupWeights.rel, map_mul, map_list_prod, List.map_ofFn, List.prod_ofFn, map_one, Function.comp_apply] at z2
    rw [Finset.prod_eq_one fun i _ => (em i).elim, one_mul, Fintype.prod_eq_single _ z1] at z2
    exact (hm.2.2.2 _ zp 1 1 1 (by simp [CuspedSurfaceGroupWeights.rel, List.prod_ofFn])).unique ⟨m1, fun i => (em i).elim, fun i => (em i).elim, fun j => by
      by_cases h : j = (G.ev v).symm ⟨.inr 0, hv _ _⟩
      exacts [h ▸ z2, z1 j h]⟩ ⟨.const _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨G.y (.inl (0, false)), G.t 0, eq_top_iff.2 fun q _ => mem_of_forall_zmod_character_trivial hP _ (Subgroup.isClosed_topologicalClosure _) (fun μ m1 m2 => ?_) q, fun D e => ?_⟩
  · have y0 := m2 _ (mem_topologicalClosure_closure_pair _ _).1
    exact congrArg Prod.fst ((hp _ zp 1 1 (fun _ => .const _) (fun e => by simp)).unique (y₁ := (μ, 1)) (y₂ := (1, 1))
      ⟨m1, rfl, fun v d => by simpa using hD v μ.ker (m1.isClosed_fiber 1) y0 (μ.normal_ker.conj_mem _ y0 _) d.2,
        fun e => by simpa [Subsingleton.elim e 0] using m2 _ (mem_topologicalClosure_closure_pair _ _).2⟩ ⟨.const _, rfl, by simp, by simp⟩)
  have : ∀ v, G.D v = D := fun v => e ▸ le_antisymm (hD v _ (Subgroup.isClosed_topologicalClosure _) (mem_topologicalClosure_closure_pair _ _).1 (mem_topologicalClosure_closure_pair _ _).2)
    (map_mem_of_mem_topologicalClosure_pair (.id F) continuous_id _ _ (hS.1 v).1 (hy _ v) (ht ▸ inv_mem (hy _ v)))
  refine ⟨this 0 ▸ hy _ 0, fun a ha hx d hd => ?_⟩
  obtain ⟨u, I, f, hf, -⟩ := hN a ha
  have k := (hR.2.2.2 0 _ (f 0) _ (by simpa using hw) hx ((hf 0 _).1 (hy _ 0))).2
  simpa [mul_assoc, this] using mul_mem (mul_mem k ((hf 0 d).1 (this 0 ▸ hd))) (inv_mem k)
end
theorem curveOrNode_holds : CurveOrNode := by
  rintro p _ Q E _ _ _ _ _ _ _ _ _ _ _ g n α β x j r κ hp a1 a2 a3 a4 a5 a6 a7 a8 a9 a0 rfl rfl c
  obtain ⟨k, E', _, _, _, _, _, _, π, φ, m, fd, c1, c2, c3, ms, mr, mj, H⟩ := onePunctureCurves_LQ_holds p Q E 1 1 α β x j r κ hp a1 a2 a3 a4 a5 a6 a7 a8 a9 a0
  have : CompactSpace π.ker := ⟨φ.surjective.range_eq ▸ isCompact_range c1⟩
  have hk : ∀ e q, (φ (κ e q) : E') = m e * φ q * (m e)⁻¹ := fun e q => by rw [mj, mj, (a7 e q).1, map_mul, map_mul, map_inv]
  obtain ⟨l, G, gd, rg, no, na⟩ := markedTreeAction_holds p hp _ E' π 1 1 _ _ _ H
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
  by_cases hl : 0 < l
  · obtain rfl := Subsingleton.elim c 0
    obtain ⟨s, hs⟩ := isConj_iff.1 (gd.2.2.2.2.2.2 0)
    have := nd_map_of_intertwining ((MulAut.conj s).trans φ.symm) (c2.comp (continuous_mulAut_conj₅ s)) ((continuous_mulAut_conj₅ s⁻¹).comp c1 |>.congr fun _ => by simp) (S' := Set.range κ)
      (by rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨(s : E')⁻¹ * m a * s, rfl⟩, fun y => φ.injective (Subtype.ext (by simp [hk, mul_assoc]))⟩)
      (nd_of_rig_of_natBy G h4 gd rg hl (fun h => (CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p hp h4 h5 0).1 (hs.symm.trans (by simp [h]))) (S := Set.range MulAut.conjNormal)
        (by rintro _ ⟨a, rfl⟩; exact (na a).elim fun I h => ⟨_, I, h.2⟩))
    exact .inl (by simpa [hs] using this)
  have ns : ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (φ ∘ x) := fun c hc hx hS => hl ((no c hc hx).1 hS).choose.pos
  refine .inr ⟨k, fd, le_antisymm (fun s hs => ?_) ?_, ?_⟩
  · obtain ⟨e, he⟩ := h3.comp ms ⟨s, hs⟩
    exact ⟨e, (mr e).symm.trans (congrArg Subtype.val he)⟩
  · rintro _ ⟨e, rfl⟩
    exact mr e ▸ (π (m e)).2
  have cy : ∀ y, φ.symm '' Cyc y = Cyc (φ.symm y) := fun y => Set.Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact map_mem_cyc_map₄ _ c2 hz)
    fun z hz => ⟨φ z, by simpa using map_mem_cyc_map₄ _ c1 hz, by simp⟩
  convert puncturedFundamentalGroup_TC_holds p {p} _ Q k _ k _ φ.symm (.refl _) (.refl _) _ _ _ c2 (fun _ => rfl) ?_ (genusZero_CV_holds p k _ E' π.ker.subtype π 1 1 _ _ _ fd hp h4 h2 continuous_subtype_val
    Subtype.val_injective h3 π.ker.range_subtype.symm h5 (CrossedProductExtension.localTheoremOneCusp_holds₂ p hp _ E' π 1 1 _ _ _ h1 h2 h3 h4 h5 h6 h7 ns)) using 1
  · rw [Set.image_insert_eq, Set.image_singleton, map_one]
    congr 1
    ext S
    constructor
    · rintro ⟨c, q, rfl⟩
      exact ⟨_, ⟨c, φ q, rfl⟩, by simp [cy]⟩
    · rintro ⟨_, ⟨c, q, rfl⟩, rfl⟩
      exact ⟨c, φ.symm q, by simp [cy]⟩
  · rintro σ σ' _ h ⟨e, he, rfl⟩
    exact ⟨m e, (funext h).trans (mr e ▸ he), fun q => by simpa using hk e (φ.symm q)⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.E

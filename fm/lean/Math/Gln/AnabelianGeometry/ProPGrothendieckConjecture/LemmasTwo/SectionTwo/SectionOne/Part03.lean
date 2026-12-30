import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
variable {p : ℕ} [hp : Fact p.Prime] {g n m : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
theorem exists_surfaceGroup_quotient_filling_marks (S : CuspidalExtension.ProPSurfaceGroup p g n P) {f : Fin m → Fin n} (hf : StrictMono f) (N : Subgroup P) [N.Normal] (a : ∀ i ∉ Set.range f, S.c i (ofAdd 1) ∈ N)
    (b : ∀ H : Subgroup P, H.Normal → IsClosed (H : Set P) → (∀ i ∉ Set.range f, S.c i (ofAdd 1) ∈ H) → N ≤ H) :
    ∃ T : CuspidalExtension.ProPSurfaceGroup p g m (P ⧸ N), (∀ i, T.a i = S.a i) ∧ (∀ i, T.b i = S.b i) ∧ ∀ j t, T.c j t = S.c (f j) t := by
  let π : P →ₜ* P ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  refine ⟨⟨fun i => S.a i, fun i => S.b i, fun j => π.comp (S.c (f j)), fun U => ?_, ?_, fun W _ _ w u v y r => ?_⟩, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨e, h⟩ := S.pro (U.comap (QuotientGroup.mk' N) QuotientGroup.continuous_mk)
    exact ⟨e, (U.toSubgroup.index_comap_of_surjective (QuotientGroup.mk'_surjective N)).symm.trans h⟩
  · have := congrArg (QuotientGroup.mk' N) S.one
    rw [CuspidalExtension.map_rel, CuspidalExtension.rel, prod_ofFn_eq_prod_ofFn_comp_strictMono hf (fun i => QuotientGroup.mk' N (S.c i (ofAdd 1))) fun i o => (QuotientGroup.eq_one_iff _).2 (a i o)] at this
    exact this
  have o1 : ∀ i ∉ Set.range f, extend f y 1 i = 1 := fun i o => extend_apply' _ _ _ o
  have o2 : ∀ j, extend f y 1 (f j) = y j := fun j => hf.injective.extend_apply _ _ j
  obtain ⟨t, ⟨c, ta, tb, tc⟩, un⟩ := S.univ W w u v (extend f y 1) (by
    rw [CuspidalExtension.rel, prod_ofFn_eq_prod_ofFn_comp_strictMono hf _ o1]
    simp only [o2]
    exact r)
  have le := b t.ker t.normal_ker (c.isClosed_fiber 1) fun i o => (tc i).trans (o1 i o)
  refine ⟨QuotientGroup.lift N t le, ⟨fun A => (QuotientGroup.isQuotientMap_mk N).isOpen_preimage.1 (c A), ta, tb, fun j => (tc _).trans (o2 j)⟩, fun s ⟨c', sa, sb, sc⟩ => ?_⟩
  have := un (s.comp (QuotientGroup.mk' N)) ⟨c'.comp_continuous QuotientGroup.continuous_mk, sa, sb, fun i => by
    by_cases o : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := o
      exact (sc j).trans (o2 j).symm
    · exact ((congrArg s ((QuotientGroup.eq_one_iff _).2 (a i o))).trans s.map_one).trans (o1 i o).symm⟩
  exact MonoidHom.ext fun d => QuotientGroup.induction_on d fun q => DFunLike.congr_fun this q
theorem c0_fill (X : Mx (cy p K Ω) 1 n P E) {ι} {f : Fin (m + 1) → Fin n} (hf : StrictMono f) {z : P} (ke : ClassPreservedAt X ι z)
    (h : ∀ j, ∃ H : Subgroup P, H.Normal ∧ IsClosed (H : Set P) ∧ (∀ i ∉ Set.range f, X.S.c i (ofAdd 1) ∈ H) ∧ X.S.c (f j) (ofAdd 1) ∈ H ∧ z ∉ H) : NodeSurvivesFilling X ι (m + 1) := by
  let B : Set P := {y | ∃ i ∉ Set.range f, y = X.S.c i (ofAdd 1)}
  let N := (Subgroup.normalClosure B).topologicalClosure
  have nN : N.Normal := Subgroup.is_normal_topologicalClosure _
  have cN : IsClosed (N : Set P) := Subgroup.isClosed_topologicalClosure _
  have a : ∀ i ∉ Set.range f, X.S.c i (ofAdd 1) ∈ N := fun i o => Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, o, rfl⟩)
  have a' : ∀ i ∉ Set.range f, ∀ t, (X.S.c i t : P ⧸ N) = 1 := fun i o t => (QuotientGroup.eq_one_iff _).2 (padicLine_mem_closed_of_generator_mem _ N cN (a i o) t)
  have b : ∀ H : Subgroup P, H.Normal → IsClosed (H : Set P) → (∀ i ∉ Set.range f, X.S.c i (ofAdd 1) ∈ H) → N ≤ H := fun H _ c u =>
    Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by rintro _ ⟨i, o, rfl⟩; exact u i o)) c
  obtain ⟨T, ta, tb, tc⟩ := exists_surfaceGroup_quotient_filling_marks X.S hf N a b
  obtain ⟨κ, hκ, cκ, ev⟩ := c0_act X
  let π : P →ₜ* P ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  let r : (⊤ : Subgroup P) →* P ⧸ N := (QuotientGroup.mk' N).comp (Subgroup.subtype ⊤)
  refine ⟨P ⧸ N, inferInstance, inferInstance, SO.V.profinite_quo N cN, T, r, ⟨z, trivial⟩, QuotientGroup.continuous_mk.comp continuous_subtype_val,
    fun d => QuotientGroup.induction_on d fun q => ⟨⟨q, trivial⟩, rfl⟩, ⟨Set.Subset.antisymm ?_ fun d o => ?_, fun u o => ?_⟩, ev.mono fun e k => ?_, ke, fun o => ?_⟩
  · rintro _ ⟨⟨u, _⟩, o, rfl⟩
    obtain rfl | ⟨i, q, t, rfl⟩ := (mem_sUnion_cuspGroups_iff X.S).1 o
    · exact (mem_sUnion_cuspGroups_iff T).2 (.inl rfl)
    by_cases w : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := w
      exact (mem_sUnion_cuspGroups_iff T).2 (.inr ⟨j, q, t, by rw [tc]; rfl⟩)
    · exact (mem_sUnion_cuspGroups_iff T).2 (.inl (show (q : P ⧸ N) * (X.S.c i t : P ⧸ N) * (q : P ⧸ N)⁻¹ = 1 by rw [a' i w, mul_one, mul_inv_cancel]))
  · obtain rfl | ⟨j, q, t, rfl⟩ := (mem_sUnion_cuspGroups_iff T).1 o
    · exact ⟨1, (mem_sUnion_cuspGroups_iff X.S).2 (.inl rfl), rfl⟩
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨⟨_, trivial⟩, (mem_sUnion_cuspGroups_iff X.S).2 (.inr ⟨f j, q, t, rfl⟩), by rw [tc]; rfl⟩
  · let s : P →* (⊤ : Subgroup P) := (MonoidHom.id P).codRestrict ⊤ fun _ => trivial
    have : N ≤ (Subgroup.closure {u : (⊤ : Subgroup P) | u.1 ∈ ⋃₀ CuspGroups₄ X.S ∧ r u = 1}).topologicalClosure.comap s :=
      Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun y o => by
        obtain ⟨_, ⟨i, w, rfl⟩, o⟩ := Group.mem_conjugatesOfSet_iff.1 o
        obtain ⟨q, rfl⟩ := isConj_iff.1 o
        exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨(mem_sUnion_cuspGroups_iff X.S).2 (.inr ⟨i, q, _, rfl⟩), (QuotientGroup.eq_one_iff _).2 (nN.conj_mem _ (a i w) q)⟩))
        ((Subgroup.isClosed_topologicalClosure _).preimage (continuous_id.subtype_mk _))
    exact this ((QuotientGroup.eq_one_iff u.1).1 o)
  · have le : N ≤ N.comap (κ e).toMonoidHom := b _ (nN.comap _) (cN.preimage (cκ e)) fun i o => by
      obtain ⟨q, u⟩ := isConj_iff.1 (k i)
      exact show κ e _ ∈ N from u ▸ nN.conj_mem _ (padicLine_mem_closed_of_generator_mem _ N cN (a i o) _) q
    have kl : ∀ l : P ⧸ N →ₜ* Multiplicative ℤ_[p], (∀ j t, l (T.c j t) = 1) → ∀ i t, l.comp π (X.S.c i t) = 1 := fun l o i t => by
      by_cases w : i ∈ Set.range f
      · obtain ⟨j, rfl⟩ := w
        exact (congrArg l (tc j t)).symm.trans (o j t)
      · exact (congrArg l (a' i w t)).trans (map_one l)
    refine ⟨QuotientGroup.map N N _ le, ⟨fun j => ⟨j, ?_⟩, fun l l' o o' => ?_⟩, fun u => ⟨⟨κ e u, trivial⟩, hκ e u, rfl⟩⟩
    · rw [tc, tc]
      exact (QuotientGroup.mk' N).map_isConj (k (f j))
    · have := (X.mark e _ (hκ e)).2 _ _ (kl l o) (kl l' o')
      simp only [ProPSurfaceGroup.om, ta, tb]
      exact this
  · have : ∃ j q t, (z : P ⧸ N) = (q * X.S.c (f j) t * q⁻¹ : P) := by
      obtain o | ⟨j, q, t, o⟩ := (mem_sUnion_cuspGroups_iff T).1 o
      · exact ⟨0, 1, 1, o.trans (by simp)⟩
      obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨j, q, t, o.trans (by rw [tc]; rfl)⟩
    obtain ⟨j, q, t, e⟩ := this
    obtain ⟨H, nH, cH, u, v, w⟩ := h j
    exact w (inv_mem_iff.1 ((mul_mem_cancel_right (nH.conj_mem _ (padicLine_mem_closed_of_generator_mem _ H cH v t) q)).1 (b H nH cH u (QuotientGroup.eq.1 e))))
theorem c0_lp (X : Mx (cy p K Ω) 1 (n + 1) P E) {ι} (h : ClassDetectedByUnramifiedCharacter X ι) : NodeSurvivesFilling X ι 1 := by
  obtain ⟨y, ke, t, c, o, u⟩ := h
  have k : ∀ i, X.S.c i (ofAdd 1) ∈ t.ker := fun i => u _ ((mem_sUnion_cuspGroups_iff X.S).2 (.inr ⟨i, 1, ofAdd 1, by simp⟩))
  exact c0_fill X (f := fun _ : Fin 1 => 0) (Subsingleton.strictMono (α := Fin 1) _) ke fun _ => ⟨t.ker, t.normal_ker, c.isClosed_fiber 1, fun i _ => k i, k _, o⟩
theorem c0_gr (X : Mx (cy p K Ω) 1 n P E) {ι} {k} (G : CuspidalGraphOfGroups P k n) (h : G.Good p (fun i => X.S.c i (ofAdd 1)) 1) (ke : ∀ e, ClassPreservedAt X ι (G.c e)) (lc : IsLocalCurveAction X ι (MarkedSurfaceGroups.VertexEdgeMarkGroups G 0) Subtype.val) :
    IsLocalCurveAction X ι (CuspGroups₄ X.S) id ∨ ClassDetectedByUnramifiedCharacter X ι ∨ NodeSurvivesFilling X ι 2 := by
  by_cases z : ∀ v, G.gv v = 0
  · obtain ⟨e, t, o⟩ := c0_cyc G X.S h z
    exact .inr (.inl ⟨_, ke e, t, o⟩)
  by_cases k0 : k = 0
  swap
  · obtain ⟨e, i, i', lt, H⟩ := c0_tail G h k0 z
    refine .inr (.inr (c0_fill X (f := ![i, i']) (Fin.strictMono_iff_lt_succ.2 fun j => by fin_cases j; exact lt) (ke e) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
    · obtain ⟨W, a, b, c, d⟩ := c0_ps X.S i'
      exact ⟨W, a, b.1, fun j o => d j fun e => o ⟨1, e.symm⟩, d _ lt.ne, fun o => c (H i' (.inr rfl) W a b.1 d o)⟩
    · obtain ⟨W, a, b, c, d⟩ := c0_ps X.S i
      exact ⟨W, a, b.1, fun j o => d j fun e => o ⟨0, e.symm⟩, d _ lt.ne', fun o => c (H i (.inl rfl) W a b.1 d o)⟩
  have r0 : G.r = 0 := by have := vertices_le_edges_of_connected G h.2.2.1; omega
  have tp := vertexGroup_eq_top_of_no_edge G h.2.2.1 k0 r0 (h.1.1 0).1
  have mm : ∀ q, q ∈ G.D 0 := fun q => tp.ge trivial
  have sj : Surjective (Subtype.val : G.D 0 → P) := fun q => ⟨⟨q, mm q⟩, rfl⟩
  have : Subsingleton (Fin (G.r + 1)) := Fin.subsingleton_iff_le_one.2 (by omega)
  subst k0
  have ik : CuspGroups₄ X.S = (Subtype.val '' ·) '' MarkedSurfaceGroups.VertexEdgeMarkGroups G 0 := by
    choose w hw using fun j => isConj_iff.1 (h.2.2.2.2.2.2 j)
    beta_reduce at hw
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ (rfl | ⟨i, q, rfl⟩)
      · exact ⟨_, .inl rfl, Set.image_singleton⟩
      · refine ⟨_, .inr ⟨.inr i, Subsingleton.elim _ _, q * w i, mm _, rfl⟩, (Set.image_preimage_eq _ sj).trans ?_⟩
        rw [range_conj_eq_cyc_conj, ← hw i]
        simp [mul_assoc]
    · rintro _ ⟨_, rfl | ⟨b | i, -, q, -, rfl⟩, rfl⟩
      · exact .inl Set.image_singleton
      · exact b.1.elim0
      · refine .inr ⟨i, q * (w i)⁻¹, (Set.image_preimage_eq _ sj).trans ?_⟩
        rw [range_conj_eq_cyc_conj, ← hw i]
        simp [mul_assoc]
  obtain ⟨κ, hκ, -⟩ := c0_act X
  obtain ⟨N, μ, c1, c2, c3, c4, c5, L, fd, F, _, _, _, M, C, θ, η, ⟨m1, m2, m3, m4, m5, m6⟩, H⟩ := lc
  refine .inl ⟨N, κ.comp ((MonoidHom.fst _ _).comp N.subtype), c1, c2, c3, fun w => (c4 w).trans ⟨fun ⟨d, e⟩ => ⟨d, e⟩, fun ⟨d, e⟩ => ⟨⟨d, mm d⟩, e⟩⟩, fun w d => hκ _ d, L, fd, F, _, _, ‹_›, M, C, θ,
    (G.D 0).subtype.comp η, ⟨m1, continuous_subtype_val.comp m2, sj.comp m3, (MonoidHom.ker_comp_of_injective _ _ Subtype.val_injective).trans m4, m5, ?_⟩, ?_⟩
  · rw [ik, m6]
    exact Set.Subset.antisymm (by rintro _ ⟨_, ⟨V, v, rfl⟩, rfl⟩; exact ⟨V, v, Set.image_image ..⟩) (by rintro _ ⟨V, v, rfl⟩; exact ⟨_, ⟨V, v, rfl⟩, Set.image_image ..⟩)
  · rintro s σ _ a ⟨e, -, b, rfl⟩
    obtain ⟨q, u⟩ := H s σ _ a ⟨e, trivial, b, rfl⟩
    exact ⟨q, fun x y o => (congrArg Subtype.val (u x y o)).trans (congrArg (q.1 * · * q.1⁻¹) (X.inj ((c5 e _).trans (hκ _ _).symm)))⟩
end ProPGrothendieck.MotivicMarkedExtensions.G

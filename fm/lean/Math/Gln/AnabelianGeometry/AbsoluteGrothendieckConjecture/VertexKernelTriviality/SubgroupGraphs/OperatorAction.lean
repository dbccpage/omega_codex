import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupGraphs.AutomorphismImages

namespace AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ HasCharacterRank IsConjugacyRepresentatives)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
variable {p : ℕ} [Fact p.Prime] {T : SubgroupTreeData F} {g : ℕ} {E : Type} [Group E] {κ : E →* MulAut F} {ι : F →* E} {σ : E}
  {u : ℤ_[p]}

omit [CompactSpace F] [T2Space F] in
theorem vertex_mk_congr {N V W : Subgroup F} {h : V ∈ T.VertexSubgroups N} {h' : W ∈ T.VertexSubgroups N} (e : V = W) :
    T.mv N V h = T.mv N W h' := by subst e; rfl
omit [CompactSpace F] [T2Space F] in
theorem dart_mk_congr {N C U U' C1 U1 U1' : Subgroup F} {h : T.AreEndsOfEdge N C U U'} {h' : T.AreEndsOfEdge N C1 U1 U1'} (e1 : C = C1)
    (e2 : U = U1) (e3 : U' = U1') : T.md N C U U' h = T.md N C1 U1 U1' h' := by subst e1 e2 e3; rfl

theorem actOf_ok (a : T.Ax p (nil F) g) (b : SubgroupGraphAllLevels p T g κ ι σ u) : (actOf a b).Ok := by
  have hm : ∀ {N : Subgroup F} {e e' : E}, PreservesSubgroup (κ e) N → PreservesSubgroup (κ e') N → PreservesSubgroup (κ (e * e')) N := fun h h' => by
    rw [map_mul]; exact preserves_subgroup_mul h h'
  refine ⟨b.operatorDatum.cont, b.operatorDatum.inn, b.operatorDatum.eqv, fun N e e' h h' v => ?_, fun N e e' h h' d => ?_, fun N f hf v => ?_,
    fun N f hf d => ?_, fun N e h d => ?_, fun N e h v k hk => ?_, fun N2 N1 e _ h2 h1 v w hvw => ?_⟩
  · obtain ⟨V, hV, rfl⟩ := exists_vertexClass_rep v
    refine (operator_apply_vertex_mk a b N (hm h h') V hV).trans (Eq.trans ?_ (congrArg _ (operator_apply_vertex_mk a b N h' V hV)).symm)
    exact (vertex_mk_congr (autImage_operator_mul e e' V)).trans (operator_apply_vertex_mk a b N h _ _).symm
  · obtain ⟨C, U, U', hC, rfl⟩ := exists_eq_md d
    refine (operator_apply_dart_mk a b N (hm h h') C U U' hC).trans (Eq.trans ?_ (congrArg _ (operator_apply_dart_mk a b N h' C U U' hC)).symm)
    exact (dart_mk_congr (autImage_operator_mul e e' C) (autImage_operator_mul e e' U) (autImage_operator_mul e e' U')).trans
      (operator_apply_dart_mk a b N h _ _ _ _).symm
  · obtain ⟨V, hV, rfl⟩ := exists_vertexClass_rep v
    exact (operator_apply_vertex_mk a b N ((preserves_operator_inclusion_iff b.operatorDatum).2 hf) V hV).trans
      ((vertex_mk_congr (autImage_operator_inclusion b.operatorDatum f V)).trans (lvOf_av_mv (a.1 N) hf V hV).symm)
  · obtain ⟨C, U, U', hC, rfl⟩ := exists_eq_md d
    exact (operator_apply_dart_mk a b N ((preserves_operator_inclusion_iff b.operatorDatum).2 hf) C U U' hC).trans ((dart_mk_congr (autImage_operator_inclusion b.operatorDatum f C)
      (autImage_operator_inclusion b.operatorDatum f U) (autImage_operator_inclusion b.operatorDatum f U')).trans (levelGraphOf_dartAction_mk (a.1 N) hf C U U' hC).symm)
  · obtain ⟨C, U, U', hC, rfl⟩ := exists_eq_md d
    have e1 := operator_apply_dart_mk a b N h C U U' hC
    refine ⟨Eq.trans ?_ (congrArg _ e1).symm, Eq.trans ?_ (congrArg _ e1).symm⟩
    · exact operator_apply_dart_mk a b N h C U' U _
    · exact operator_apply_vertex_mk a b N h U' _
  · obtain ⟨V, hV, rfl⟩ := exists_vertexClass_rep v
    obtain ⟨m, hm, h1⟩ := (mem_levelGraphOf_vertexKernel_iff (a.1 N) V hV k).1 hk
    have h2 := vertexKernel_autImage_of_preserves (b.operatorDatum.cont e) h h1
    rw [map_mul] at h2
    have h3 := (mem_levelGraphOf_vertexKernel_iff (a.1 N) _ ((b.one N).eV e h V hV) (κ e k)).2 ⟨_, (h m).2 hm, h2⟩
    exact (congrArg (fun v => κ e k ∈ ((sysOf a).X N).K v) (operator_apply_vertex_mk a b N h V hV)).mpr h3
  · obtain ⟨V, hV, hI, rfl, rfl⟩ := hvw
    have e1 := stabiliserImage_autImage_of_preserves (p := p) (b.operatorDatum.cont e) h1 V
    exact ⟨cA (κ e) V, (b.one N2).eV e h2 V hV, e1 ▸ (b.one N1).eV e h1 _ hI, operator_apply_vertex_mk a b N2 h2 V hV,
      (operator_apply_vertex_mk a b N1 h1 _ hI).trans (vertex_mk_congr e1.symm)⟩

omit [CompactSpace F] [T2Space F] in
theorem exists_other_end_of_edge_le {N : Subgroup F} (a : T.Ax1 p (nil F) g N) (b : SubgroupGraphEquivariance p T κ ι σ u N) {C V : Subgroup F}
    (hC : C ∈ T.Ed N) (hV : V ∈ T.VertexSubgroups N) (h : C ≤ V) : ∃ W : Subgroup F, T.AreEndsOfEdge N C W V := by
  obtain ⟨V1, V2, e⟩ := b.ends C hC
  rcases a.two C V1 V2 e V hV h with rfl | rfl
  · exact ⟨V2, e.1, e.2.2.1, e.2.1, e.2.2.2.1.symm, e.2.2.2.2.2, e.2.2.2.2.1⟩
  · exact ⟨V1, e⟩
omit [CompactSpace F] [T2Space F] in
theorem preserves_of_apply_mul_inv_mem {φ : MulAut F} {N : Subgroup F} (h : ∀ f : F, φ f * f⁻¹ ∈ N) : PreservesSubgroup φ N := fun f =>
  ⟨fun h' => by simpa using N.mul_mem (N.inv_mem (h f)) h', fun h' => by simpa using N.mul_mem (h f) h'⟩

omit [CompactSpace F] [T2Space F] in
theorem actOf_small (a : T.Ax p (nil F) g) (b : SubgroupGraphAllLevels p T g κ ι σ u) : (actOf a b).Small p σ := by
  intro N
  obtain ⟨j, h1, h2⟩ := (b.one N).sm
  have hk := preserves_of_apply_mul_inv_mem h1
  refine ⟨j, hk, fun v => ?_, fun d => ?_, fun f _ => h1 f⟩
  · obtain ⟨V, hV, rfl⟩ := exists_vertexClass_rep v
    obtain ⟨C, hC, h⟩ := (b.one N).flag V hV
    obtain ⟨W, e⟩ := exists_other_end_of_edge_le (a.1 N) (b.one N) hC hV h
    obtain ⟨m, hm, -, -, e3⟩ := h2 C W V e
    exact (operator_apply_vertex_mk a b N hk V hV).trans (vertexClass_eq_iff_conj.2 ⟨m, hm, e3⟩).symm
  · obtain ⟨C, U, U', hC, rfl⟩ := exists_eq_md d
    exact (operator_apply_dart_mk a b N hk C U U' hC).trans (md_eq_md_iff.2 (h2 C U U' hC)).symm

omit [CompactSpace F] [T2Space F] in
theorem nonempty_dart_sysOf (a : T.Ax p (nil F) g) (b : SubgroupGraphAllLevels p T g κ ι σ u) (N : OpenSubgroup F) :
    Nonempty ((sysOf a).X N).Dt := by
  obtain ⟨V, hV⟩ := (b.one N).ne
  obtain ⟨C, hC, -⟩ := (b.one N).flag V hV
  obtain ⟨V1, V2, e⟩ := (b.one N).ends C hC
  exact ⟨T.md N C V1 V2 e⟩

omit [CompactSpace F] [T2Space F] in
theorem conj_end_eq_of_conj_other_end_eq {N : Subgroup F} (a : T.Ax1 p (nil F) g N) {C U U' : Subgroup F} (hC : T.AreEndsOfEdge N C U U') {s : F}
    (hs : s ∈ SubgroupNormaliser N) (h1 : cj s C = C) (h2 : cj s U' = U') : cj s U = U := by
  have he := conjSubgroupTriple_mem_Ds a s hs (C, U, U') hC
  rcases a.two C U U' hC _ he.2.1 (by
    have := cj_le_cj_of_le s hC.2.2.2.2.1
    rwa [h1] at this) with e | e
  · exact e
  · exact absurd (e.trans h2.symm) he.2.2.2.1

omit [CompactSpace F] [T2Space F] in
theorem exists_mul_zpow_inv_mem_of_mem_procyclic {N : OpenSubgroup F} {ν c : F} (hc : c ∈ Cyc ν) : ∃ i : ℤ, c * (ν ^ i)⁻¹ ∈ N := by
  have ho : IsOpen {y : F | c * y⁻¹ ∈ N} := N.isOpen.preimage (f := fun y : F => c * y⁻¹) (by fun_prop)
  obtain ⟨_, h, i, rfl⟩ := mem_closure_iff.1 hc _ ho (by simp)
  exact ⟨i, h⟩

omit [CompactSpace F] [T2Space F] in
theorem dartStabiliserCyclic_sysOf (a : T.Ax p (nil F) g) (b : SubgroupGraphAllLevels p T g κ ι σ u) : DartStabiliserCyclic (sysOf a) := by
  intro M A d hMA
  obtain ⟨C, U, U', hC, rfl⟩ := exists_eq_md d
  obtain ⟨ν, ⟨⟨n1, n2⟩, n3⟩, h⟩ := (b.one M).cyc C U U' hC A A.isOpen hMA.2
  refine ⟨ν, n1, (levelGraphOf_dartAction_mk (a.1 M) (hMA.2 n1) C U U' hC).trans (dart_mk_congr (mem_Nm_iff_cj_eq.1 n2)
    (conj_end_eq_of_conj_other_end_eq (a.1 M) hC (hMA.2 n1) (mem_Nm_iff_cj_eq.1 n2) (mem_Nm_iff_cj_eq.1 n3)) (mem_Nm_iff_cj_eq.1 n3)), fun s hs e => ?_⟩
  obtain ⟨m, hm, e1, -, e3⟩ := md_eq_md_iff.1 ((levelGraphOf_dartAction_mk (a.1 M) (hMA.2 hs) C U U' hC).symm.trans e)
  obtain ⟨c, hc, hk⟩ := h (m * s) ⟨⟨A.toSubgroup.mul_mem (hMA.1 hm) hs, mem_Nm_iff_cj_eq.2 (by rw [cj_mul_eq_cj_cj, ← e1])⟩,
    mem_Nm_iff_cj_eq.2 (by rw [cj_mul_eq_cj_cj, ← e3])⟩
  obtain ⟨i, hi⟩ := exists_mul_zpow_inv_mem_of_mem_procyclic (N := M) hc
  have k1 := (mem_levelGraphOf_vertexKernel_iff (a.1 M) U' hC.2.2.1 (s * c⁻¹)).2 ⟨m, hm, by rwa [← mul_assoc]⟩
  have k2 : c * (ν ^ i)⁻¹ ∈ (levelGraphOf (a.1 M)).K (T.mv M U' hC.2.2.1) := Subgroup.mem_sup_left hi
  refine ⟨i, ?_⟩
  have := Subgroup.mul_mem _ k1 k2
  rw [mul_assoc, inv_mul_cancel_left] at this
  exact this

end
end AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs

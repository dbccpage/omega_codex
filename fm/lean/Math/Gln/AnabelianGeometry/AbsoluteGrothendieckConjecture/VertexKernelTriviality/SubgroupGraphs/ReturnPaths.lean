import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupGraphs.DescendingEdges

namespace AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ HasCharacterRank IsConjugacyRepresentatives)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]
variable {p : ℕ} [Fact p.Prime] {T : SubgroupTreeData F} {g : ℕ} {E : Type} [Group E] {κ : E →* MulAut F} {ι : F →* E} {σ : E}
  {u : ℤ_[p]}
variable {M A : OpenSubgroup F}

theorem exists_path_to_alive_vertex (a : T.Ax p (nil F) g) (b : SubgroupGraphAllLevels p T g κ ι σ u) (hMA : Nle M A) {e : E} (hM : PreservesSubgroup (κ e) M)
    (hA : PreservesSubgroup (κ e) A) (n : ℕ) : ∀ V ∈ T.VertexSubgroups M, distToAlive p T M A V < n → (∃ m ∈ A, cA (κ e) V = cj m V) →
      ∃ W : Subgroup F, HasNontrivialEdgeStabiliser p T A M W ∧ (∃ m ∈ A, cA (κ e) W = cj m W) ∧
        Relation.ReflTransGen (edgeStepMovedByConj T M A (κ e)) V W := by
  induction n with
  | zero => exact fun V _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rintro V hV hn ⟨m, hm, e1⟩
    by_cases h : HasNontrivialEdgeStabiliser p T A M V
    · exact ⟨V, h, ⟨m, hm, e1⟩, Relation.ReflTransGen.refl⟩
    obtain ⟨C, hC⟩ := exists_descendingEdge_of_not_alive a b hMA hV h
    obtain ⟨s, hs, e2, e3⟩ := descendingEdge_unique_up_to_conj a b hMA hm hC (e1 ▸ descendingEdge_autImage b hM hA hC)
    obtain ⟨W, h1, h2⟩ := hC
    have hst := edgeStepMovedByConj_of_eq_conj (a.1 M) hMA.2 h1 (en_cA_of_kp (b.one M) hM h1) hs e2 (e1.trans e3)
    have ⟨_, _, m', hm', _, _, e4⟩ := hst
    obtain ⟨W', c1, c2, c3⟩ := ih W h1.2.2.1 (by omega) ⟨m', hm', e4⟩
    exact ⟨W', c1, c2, c3.head hst⟩

theorem leglessChains_of_reflTransGen (a : T.Ax p (nil F) g) (b : SubgroupGraphAllLevels p T g κ ι σ u) (hMA : Nle M A) {e : E} (hM : PreservesSubgroup (κ e) M)
    {V W : Subgroup F} (hV : V ∈ T.VertexSubgroups M) (h : Relation.ReflTransGen (edgeStepMovedByConj T M A (κ e)) V W) :
    ∀ hW : W ∈ T.VertexSubgroups M, (actOf a b).JoinedByInvariantDarts M A e (T.mv M V hV) (T.mv M W hW) := by
  induction h with
  | refl => exact fun _ => Relation.ReflTransGen.refl
  | tail _ h ih =>
    obtain ⟨C, hC, m, hm, e1, e2, e3⟩ := h
    exact fun _ => (ih hC.2.1).tail ⟨T.md M C _ _ hC, rfl, rfl, m, hm, (operator_apply_dart_mk a b M hM _ _ _ hC).trans
      ((dart_mk_congr e1 e2 e3).trans (levelGraphOf_dartAction_mk (a.1 M) (hMA.2 hm) _ _ _ hC).symm)⟩

theorem returnPathsExist_holds : ReturnPathsExist p := by
  intro F _ _ _ _ _ _ g T a E _ κ ι σ u b _ M A e v hMA hM hA ⟨j, hj⟩ ⟨m, hm, hv⟩
  obtain ⟨V, hV, rfl⟩ := exists_vertexClass_rep v
  have hM' : PreservesSubgroup (κ e) M := hM
  have hA' : PreservesSubgroup (κ e) A := hA
  obtain ⟨s, hs, e1⟩ := vertexClass_eq_iff_conj.1 (((operator_apply_vertex_mk a b M hM' V hV).symm.trans
    (hv.trans (lvOf_av_mv (a.1 M) (hMA.2 hm) V hV))).symm)
  obtain ⟨W, w1, w2, w3⟩ := exists_path_to_alive_vertex a b hMA hM' hA' _ V hV (Nat.lt_succ_self _)
    ⟨s * m, A.toSubgroup.mul_mem (hMA.1 hs) hm, by rw [e1, cj_mul_eq_cj_cj]⟩
  obtain ⟨V0, c1, c2, c3⟩ := exists_path_to_vertex_over_vertex a b hMA hM' hA' (j := j) (fun C U U' hC => by
    have hk : PreservesSubgroup (κ ((show E from e) ^ p ^ j)) M := by rw [map_pow]; exact preserves_subgroup_pow hM' _
    obtain ⟨t, ht, h⟩ := hj (T.md M C U U' hC)
    obtain ⟨r, hr, f1, f2, -⟩ := md_eq_md_iff.1 (((operator_apply_dart_mk a b M hk C U U' hC).symm.trans
      (h.trans (levelGraphOf_dartAction_mk (a.1 M) (hMA.2 ht) C U U' hC))).symm)
    exact ⟨r * t, A.toSubgroup.mul_mem (hMA.1 hr) ht, f1.trans (cj_mul_eq_cj_cj _ _ _).symm,
      f2.trans (cj_mul_eq_cj_cj _ _ _).symm⟩) w1 w2
  exact ⟨T.mv M V0 c1, T.mv A _ c2, ⟨V0, c1, c2, rfl, rfl⟩, leglessChains_of_reflTransGen a b hMA hM' hV (w3.trans c3) c1⟩

end
end AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs

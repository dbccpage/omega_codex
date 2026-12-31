import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.LevelGraphLemmas

namespace AbsoluteGrothendieck.VertexKernelTriviality.TwoLevelGraphComparison
open AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem cj_Nm_comm (h : F) (X : Subgroup F) : cj h (SubgroupNormaliser X) = SubgroupNormaliser (cj h X) := by
  ext y
  rw [mem_cj_iff_conj_mem, mem_Nm_iff_cj_eq, mem_Nm_iff_cj_eq]
  constructor
  · intro e
    rw [← cj_mul_eq_cj_cj, show y * h = h * (h⁻¹ * y * h) by group, cj_mul_eq_cj_cj, e]
  · intro e
    rw [cj_mul_eq_cj_cj, cj_mul_eq_cj_cj, e, cj_inv_cj_eq_self]
theorem cj_Op_of_mem_Nm {p : ℕ} {N : Subgroup F} {h : F} (hh : h ∈ SubgroupNormaliser N) : cj h (LevelTreeComparison.Op p N) = LevelTreeComparison.Op p N :=
  mem_Nm_iff_cj_eq.1 (le_normaliser_of_conj_mem₂ (H := SubgroupNormaliser N) (fun _ hg _ hu => memProPResidual_conj_mem hg hu) hh)
theorem levelImage_conjSubgroup {p : ℕ} {N : Subgroup F} {h : F} (hh : h ∈ SubgroupNormaliser N) (X : Subgroup F) :
    Im p N (cj h X) = cj h (Im p N X) := by
  have e1 : cj h (Im p N X) = cj h (N ⊓ SubgroupNormaliser X) ⊔ cj h (LevelTreeComparison.Op p N) := Subgroup.map_sup _ _ _
  have e2 : cj h (N ⊓ SubgroupNormaliser X) = cj h N ⊓ cj h (SubgroupNormaliser X) := by
    ext y
    simp only [mem_cj_iff_conj_mem, Subgroup.mem_inf]
  rw [e1, e2, cj_Op_of_mem_Nm hh, mem_Nm_iff_cj_eq.1 hh, cj_Nm_comm]
  rfl
omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem cj_eq_cj_inv_mul_of_cj_mul_eq {u h m : F} {X : Subgroup F} (e : cj (u * h) X = cj m X) : cj h X = cj (u⁻¹ * m) X := by
  rw [cj_mul_eq_cj_cj, ← e, ← cj_mul_eq_cj_cj, inv_mul_cancel_left]

variable {p : ℕ} [Fact p.Prime] {T : SubgroupTreeData F} {n : ℕ} {x : Fin n → F} {g : ℕ} {N2 N1 : Subgroup F}

theorem exists_eq_mv_Im_of_Ov (a1 : T.Ax1 p x g N1) (h21 : N2 ≤ N1) {V : Subgroup F} {hV : V ∈ T.VertexSubgroups N2} {w : T.VertexClasses₂ N1}
    (h : T.VertexLiesOver p N2 N1 (T.mv N2 V hV) w) : ∃ h' : Im p N1 V ∈ T.VertexSubgroups N1, w = T.mv N1 (Im p N1 V) h' := by
  obtain ⟨W, hW, h', e, rfl⟩ := h
  obtain ⟨u, hu, rfl⟩ := vertexClass_eq_iff_conj.1 e
  have hn : u ∈ SubgroupNormaliser N1 := le_normaliser_self N1 (h21 hu)
  have h1 : Im p N1 V ∈ T.VertexSubgroups N1 := by
    have := a1.eqV u⁻¹ ((SubgroupNormaliser N1).inv_mem hn) _ h'
    rwa [levelImage_conjSubgroup hn, cj_inv_cj_eq_self] at this
  exact ⟨h1, (vertexClass_eq_iff_conj.2 ⟨u, h21 hu, levelImage_conjSubgroup hn V⟩).symm⟩

theorem exists_dart_action_eq_of_movesTripleAs (a2 : T.Ax1 p x g N2) (h12 : N1 ≤ SubgroupNormaliser N2) {C U U' : Subgroup F} (hC : T.AreEndsOfEdge N2 C U U') {h u : F}
    (hh : h ∈ SubgroupNormaliser N2) (hu : u ∈ N1) (hm : MovesTripleAs N1 (u * h) C U U') :
    ∃ m ∈ N1, (levelGraphOf a2).ad h (T.md N2 C U U' hC) = (levelGraphOf a2).ad m (T.md N2 C U U' hC) := by
  obtain ⟨m, hm, e1, e2, e3⟩ := hm
  have hk : u⁻¹ * m ∈ N1 := N1.mul_mem (N1.inv_mem hu) hm
  refine ⟨u⁻¹ * m, hk, ?_⟩
  rw [levelGraphOf_dartAction_mk a2 hh, levelGraphOf_dartAction_mk a2 (h12 hk)]
  exact md_eq_md_iff.2 ⟨1, N2.one_mem, by rw [cj_one_eq_self, cj_eq_cj_inv_mul_of_cj_mul_eq e1], by rw [cj_one_eq_self, cj_eq_cj_inv_mul_of_cj_mul_eq e2],
    by rw [cj_one_eq_self, cj_eq_cj_inv_mul_of_cj_mul_eq e3]⟩

theorem levelGraph_chain_of_path (a2 : T.Ax1 p x g N2) (h12 : N1 ≤ SubgroupNormaliser N2) {A B : F → Prop}
    (hB : ∀ h : F, B h → h ∈ SubgroupNormaliser N2 ∧ ∃ u ∈ N1, A (u * h)) {U U' : Subgroup F} (hU : U ∈ T.VertexSubgroups N2)
    (hp : T.Path N2 N1 A U U') : ∀ hU' : U' ∈ T.VertexSubgroups N2, (levelGraphOf a2).JoinedByStableDarts N1 B (T.mv N2 U hU) (T.mv N2 U' hU') := by
  induction hp with
  | refl => exact fun _ => Relation.ReflTransGen.refl
  | tail _ hs ih =>
    intro hU'
    obtain ⟨C, hC, hA⟩ := hs
    refine Relation.ReflTransGen.tail (ih hC.2.1) ⟨T.md N2 C _ _ hC, rfl, rfl, fun h hh => ?_⟩
    obtain ⟨h1, u, hu, h2⟩ := hB h hh
    exact exists_dart_action_eq_of_movesTripleAs a2 h12 hC h1 hu (hA _ h2)

theorem inf_normaliser_sup_eq_stabiliser_inf (a2 : T.Ax1 p x g N2) (h21 : N2 ≤ N1) (h12 : N1 ≤ SubgroupNormaliser N2) (V : Subgroup F) (hV : V ∈ T.VertexSubgroups N2) :
    (N1 ⊓ SubgroupNormaliser V) ⊔ N2 = (levelGraphOf a2).VertexStabiliser (T.mv N2 V hV) ⊓ N1 := by
  refine le_antisymm (sup_le (fun h hh => ⟨⟨h12 hh.1, ?_⟩, hh.1⟩)
    fun u hu => ⟨⟨le_normaliser_self N2 hu, (levelGraphOf a2).vertexAction_trivial u hu _⟩, h21 hu⟩) fun h hh => ?_
  · rw [lvOf_av_mv a2 (h12 hh.1)]
    exact vertexClass_eq_iff_conj.2 ⟨1, N2.one_mem, by rw [cj_one_eq_self, mem_Nm_iff_cj_eq.1 hh.2]⟩
  · have e : (levelGraphOf a2).av h (T.mv N2 V hV) = T.mv N2 V hV := hh.1.2
    rw [lvOf_av_mv a2 (h12 hh.2)] at e
    obtain ⟨u, hu, e⟩ := vertexClass_eq_iff_conj.1 e
    have h1 : u * h ∈ N1 ⊓ SubgroupNormaliser V := ⟨N1.mul_mem (h21 hu) hh.2, mem_Nm_iff_cj_eq.2 (by rw [cj_mul_eq_cj_cj, ← e])⟩
    have := ((N1 ⊓ SubgroupNormaliser V) ⊔ N2).mul_mem (Subgroup.mem_sup_right (N2.inv_mem hu)) (Subgroup.mem_sup_left h1)
    simpa using this

theorem exists_conj_fixing_of_dart_fixed (a1 : T.Ax1 p x g N1) {C U U' : Subgroup F} (hC : T.AreEndsOfEdge N1 C U U') {h : F} (hh : h ∈ SubgroupNormaliser N1)
    (e : (levelGraphOf a1).ad h (T.md N1 C U U' hC) = T.md N1 C U U' hC) :
    ∃ u ∈ N1, cj (u * h) C = C ∧ cj (u * h) U = U := by
  rw [levelGraphOf_dartAction_mk a1 hh] at e
  obtain ⟨u, hu, e1, e2, -⟩ := md_eq_md_iff.1 e
  exact ⟨u, hu, by rw [cj_mul_eq_cj_cj, ← e1], by rw [cj_mul_eq_cj_cj, ← e2]⟩

end
end AbsoluteGrothendieck.VertexKernelTriviality.TwoLevelGraphComparison

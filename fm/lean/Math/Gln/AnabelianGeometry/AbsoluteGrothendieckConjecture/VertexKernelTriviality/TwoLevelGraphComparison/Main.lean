import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.TwoLevelGraphComparison.ImagesOfConjugates

namespace AbsoluteGrothendieck.VertexKernelTriviality.TwoLevelGraphComparison
open AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
variable {p : ℕ} [Fact p.Prime] {T : SubgroupTreeData F} {n : ℕ} {x : Fin n → F} {g : ℕ} {N2 N1 : Subgroup F}
variable (a2 : T.Ax1 p x g N2) (a1 : T.Ax1 p x g N1)

include a1 in
theorem vertexOver_unique (h21 : N2 ≤ N1) (v : T.VertexClasses₂ N2) (w w' : T.VertexClasses₂ N1) (h : T.VertexLiesOver p N2 N1 v w) (h' : T.VertexLiesOver p N2 N1 v w') :
    w = w' := by
  obtain ⟨V, hV, rfl⟩ := exists_vertexClass_rep v
  obtain ⟨_, rfl⟩ := exists_eq_mv_Im_of_Ov a1 h21 h
  obtain ⟨_, rfl⟩ := exists_eq_mv_Im_of_Ov a1 h21 h'
  rfl
theorem exists_vertexOver (b : T.Ax2 p x N2 N1) (w : T.VertexClasses₂ N1) : ∃ v : T.VertexClasses₂ N2, T.VertexLiesOver p N2 N1 v w := by
  obtain ⟨W, hW, rfl⟩ := exists_vertexClass_rep w
  obtain ⟨V, hV, rfl⟩ := b.ex W hW
  exact ⟨_, V, hV, hW, rfl, rfl⟩
theorem vertexOver_equivariant (h : F) (hh : h ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1) (v : T.VertexClasses₂ N2) (w : T.VertexClasses₂ N1) (o : T.VertexLiesOver p N2 N1 v w) :
    T.VertexLiesOver p N2 N1 ((levelGraphOf a2).av h v) ((levelGraphOf a1).av h w) := by
  obtain ⟨V, hV, h', rfl, rfl⟩ := o
  rw [lvOf_av_mv a2 hh.1, lvOf_av_mv a1 hh.2]
  refine ⟨cj h V, a2.eqV h hh.1 V hV, by rw [levelImage_conjSubgroup hh.2]; exact a1.eqV h hh.2 _ h', rfl, ?_⟩
  exact vertexClass_eq_iff_conj.2 ⟨1, N1.one_mem, by rw [cj_one_eq_self, levelImage_conjSubgroup hh.2]⟩
theorem vertices_over_same_conjugate (b : T.Ax2 p x N2 N1) (h12 : N1 ≤ SubgroupNormaliser N2) (v v' : T.VertexClasses₂ N2) (w : T.VertexClasses₂ N1) (o : T.VertexLiesOver p N2 N1 v w)
    (o' : T.VertexLiesOver p N2 N1 v' w) : ∃ u ∈ N1, (levelGraphOf a2).av u v = v' := by
  obtain ⟨V, hV, h1, rfl, rfl⟩ := o
  obtain ⟨V', hV', h1', rfl, e⟩ := o'
  obtain ⟨u, hu, e⟩ := vertexClass_eq_iff_conj.1 e
  rw [← levelImage_conjSubgroup (le_normaliser_self N1 hu)] at e
  obtain ⟨m, hm, e'⟩ := b.orb (cj u V) (a2.eqV u (h12 hu) V hV) V' hV' (e ▸ h1') e
  have hk : m * u ∈ N1 := N1.mul_mem (memProPResidual_le hm) hu
  refine ⟨m * u, hk, ?_⟩
  rw [lvOf_av_mv a2 (h12 hk)]
  exact vertexClass_eq_iff_conj.2 ⟨1, N2.one_mem, by rw [cj_one_eq_self, cj_mul_eq_cj_cj, e']⟩
theorem mem_vertexKernel_iff_of_vertexOver (b : T.Ax2 p x N2 N1) (h21 : N2 ≤ N1) (h12 : N1 ≤ SubgroupNormaliser N2) (v : T.VertexClasses₂ N2) (w : T.VertexClasses₂ N1)
    (o : T.VertexLiesOver p N2 N1 v w) (k : F) (hk : k ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1) :
    k ∈ (levelGraphOf a1).K w ↔ ∃ u ∈ N1, u * k ∈ (levelGraphOf a2).K v := by
  obtain ⟨V, hV, h1, rfl, rfl⟩ := o
  rw [mem_levelGraphOf_vertexKernel_iff a1]
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨m, hm, h⟩ := b.kernel_lifts V hV h1 _ ((SubgroupNormaliser N2).mul_mem (h12 hu) hk.1) h
    exact ⟨m * u, N1.mul_mem hm hu, (mem_levelGraphOf_vertexKernel_iff a2 V hV _).2 ⟨1, N2.one_mem, by rwa [one_mul, mul_assoc]⟩⟩
  · rintro ⟨u, hu, h⟩
    obtain ⟨m, hm, h⟩ := (mem_levelGraphOf_vertexKernel_iff a2 V hV _).1 h
    have hmu : m * u ∈ N1 := N1.mul_mem (h21 hm) hu
    rw [← mul_assoc] at h
    exact ⟨m * u, hmu, b.kernel_descends V hV h1 _ ((SubgroupNormaliser N1).mul_mem (le_normaliser_self N1 hmu) hk.2) h⟩
theorem exists_dart_below_fixed_mod_level (b : T.Ax2 p x N2 N1) (h21 : N2 ≤ N1) (h12 : N1 ≤ SubgroupNormaliser N2)
    (H : ∀ (v : T.VertexClasses₂ N2) (w : T.VertexClasses₂ N1), T.VertexLiesOver p N2 N1 v w → ∀ k ∈ (levelGraphOf a2).K v, k ∈ N1 → k ∈ N2) :
    (∀ v : T.VertexClasses₂ N2, ∃ w : T.VertexClasses₂ N1, T.VertexLiesOver p N2 N1 v w) ∧ (∀ (v : T.VertexClasses₂ N2) (w : T.VertexClasses₂ N1), T.VertexLiesOver p N2 N1 v w →
      ∃ s : Fin ((levelGraphOf a1).de w + 1) → F, Subgroup.closure (Set.range s) ⊔ N2 = (levelGraphOf a2).VertexStabiliser v ⊓ N1) ∧
    ∀ d : T.DartClasses N2, ∃ e : T.DartClasses N1, ∀ h ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1, (levelGraphOf a1).ad h e = e →
      ∃ u ∈ N1, (levelGraphOf a2).ad h d = (levelGraphOf a2).ad u d := by
  obtain ⟨u1, u2⟩ := b.un fun V hV h1 s hs hk =>
    H _ _ ⟨V, hV, h1, rfl, rfl⟩ s ((mem_levelGraphOf_vertexKernel_iff a2 V hV s).2 ⟨1, N2.one_mem, by rwa [one_mul]⟩) hs
  refine ⟨fun v => ?_, fun v w o => ?_, fun d => ?_⟩
  · obtain ⟨V, hV, rfl⟩ := exists_vertexClass_rep v
    exact ⟨_, V, hV, (u1 V hV).1, rfl, rfl⟩
  · obtain ⟨V, hV, h1, rfl, rfl⟩ := o
    rw [lvOf_de_mv a1, ← inf_normaliser_sup_eq_stabiliser_inf a2 h21 h12]
    exact (u1 V hV).2
  · obtain ⟨C, U, U', hC, rfl⟩ := exists_eq_md d
    obtain ⟨h1, h2⟩ := u2 C U U' hC
    refine ⟨T.md N1 _ _ _ h1, fun h hh e => ?_⟩
    obtain ⟨u, hu, e1, e2⟩ := exists_conj_fixing_of_dart_fixed a1 h1 hh.2 e
    exact exists_dart_action_eq_of_movesTripleAs a2 h12 hC hh.1 hu
      (h2 _ ⟨(SubgroupNormaliser N2).mul_mem (h12 hu) hh.1, (SubgroupNormaliser N1).mul_mem (le_normaliser_self N1 hu) hh.2⟩ e1 e2)
theorem exists_chain_over_dart (b : T.Ax2 p x N2 N1) (h21 : N2 ≤ N1) (h12 : N1 ≤ SubgroupNormaliser N2) (e : T.DartClasses N1) :
    (∃ d : T.DartClasses N2, ∀ h ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1, (levelGraphOf a2).ad h d = d → (levelGraphOf a1).ad h e = e) ∧
    ∃ v v' : T.VertexClasses₂ N2, T.VertexLiesOver p N2 N1 v ((levelGraphOf a1).src e) ∧ T.VertexLiesOver p N2 N1 v' ((levelGraphOf a1).tgt e) ∧
      (levelGraphOf a2).JoinedByStableDarts N1 (fun h : F => h ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1 ∧ (levelGraphOf a1).ad h e = e) v v' := by
  obtain ⟨C, V1, V2, hC, rfl⟩ := exists_eq_md e
  obtain ⟨⟨C', U, U', hC', i1, i2⟩, A, hA, A', hA', j1, j2, hp⟩ := b.chE C V1 V2 hC
  constructor
  · refine ⟨T.md N2 C' U U' hC', fun h hh e => ?_⟩
    obtain ⟨u, hu, e1, e2⟩ := exists_conj_fixing_of_dart_fixed a2 hC' hh.1 e
    have hn : u * h ∈ SubgroupNormaliser N1 := (SubgroupNormaliser N1).mul_mem (le_normaliser_self N1 (h21 hu)) hh.2
    have f1 : cj (u * h) C = C := by rw [← i1, ← levelImage_conjSubgroup hn, e1]
    have f2 : cj (u * h) V1 = V1 := by rw [← i2, ← levelImage_conjSubgroup hn, e2]
    have f3 : cj (u * h) V2 = V2 := by
      have hle : C ≤ cj (u * h) V2 := by
        have := cj_le_cj_of_le (u * h) hC.2.2.2.2.2
        rwa [f1] at this
      rcases a1.two C V1 V2 hC _ (a1.eqV _ hn V2 hC.2.2.1) hle with e3 | e3
      · have := congrArg (cj (u * h)⁻¹) (f2.trans e3.symm)
        rw [cj_inv_cj_eq_self, cj_inv_cj_eq_self] at this
        exact absurd this hC.2.2.2.1
      · exact e3
    rw [levelGraphOf_dartAction_mk a1 hh.2]
    exact md_eq_md_iff.2 ⟨u, h21 hu, by rw [← cj_mul_eq_cj_cj, f1], by rw [← cj_mul_eq_cj_cj, f2], by rw [← cj_mul_eq_cj_cj, f3]⟩
  · subst j1 j2
    refine ⟨T.mv N2 A hA, T.mv N2 A' hA', ⟨A, hA, hC.2.1, rfl, rfl⟩, ⟨A', hA', hC.2.2.1, rfl, rfl⟩,
      levelGraph_chain_of_path a2 h12 (fun h hh => ⟨hh.1.1, ?_⟩) hA hp hA'⟩
    obtain ⟨u, hu, e1, e2⟩ := exists_conj_fixing_of_dart_fixed a1 hC hh.1.2 hh.2
    exact ⟨u, hu, ⟨(SubgroupNormaliser N2).mul_mem (h12 hu) hh.1.1, (SubgroupNormaliser N1).mul_mem (le_normaliser_self N1 hu) hh.1.2⟩, e1, e2⟩
theorem exists_chain_over_leg (b : T.Ax2 p x N2 N1) (h12 : N1 ≤ SubgroupNormaliser N2) (j : Fin n) (f : F) :
    ∃ v : T.VertexClasses₂ N2, T.VertexLiesOver p N2 N1 v ((levelGraphOf a1).leg j f) ∧
      (levelGraphOf a2).JoinedByStableDarts N1 (fun h : F => h ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1 ∧ InC (x j) f h) v ((levelGraphOf a2).leg j f) := by
  obtain ⟨V, hV, hc⟩ := (a1.leg j f).exists
  obtain ⟨A, hA, A', hA', rfl, hc', hp⟩ := b.chL j f V hV hc
  rw [levelGraphOf_leg_eq_of_cuspGroup_le a1 j f _ hV hc, levelGraphOf_leg_eq_of_cuspGroup_le a2 j f _ hA' hc']
  exact ⟨T.mv N2 A hA, ⟨A, hA, hV, rfl, rfl⟩,
    levelGraph_chain_of_path a2 h12 (fun h hh => ⟨hh.1.1, 1, N1.one_mem, by rwa [one_mul]⟩) hA hp hA'⟩

theorem levelGraphOf_pair {N2 N1 : OpenSubgroup F} (a2 : T.Ax1 p x g N2.toSubgroup) (a1 : T.Ax1 p x g N1.toSubgroup)
    (b : T.Ax2 p x N2.toSubgroup N1.toSubgroup) (h : Nle N2 N1) :
    Pair (levelGraphOf a2) (levelGraphOf a1) (T.VertexLiesOver p N2.toSubgroup N1.toSubgroup) x :=
  ⟨vertexOver_unique a1 h.1, exists_vertexOver b, vertexOver_equivariant a2 a1, vertices_over_same_conjugate a2 b h.2, mem_vertexKernel_iff_of_vertexOver a2 a1 b h.1 h.2, exists_dart_below_fixed_mod_level a2 a1 b h.1 h.2,
    exists_chain_over_dart a2 a1 b h.1 h.2, exists_chain_over_leg a2 a1 b h.2⟩

end
end AbsoluteGrothendieck.VertexKernelTriviality.TwoLevelGraphComparison

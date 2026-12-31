import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.OpenSubgroupPowers

namespace AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem conj_mem_levelVertices_and_levelEdges (hL : LevelTrees p) (hp : p ≠ 2) {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n : ℕ}
    {α β : Fin g → π.ker} {x : Fin n → π.ker} (H : IsMarkedProfiniteSurfaceExtension p π α β x) {N : Subgroup π.ker} (ho : IsOpen (N : Set π.ker))
    {s : π.ker} (hs : s ∈ nz N) (X : Subgroup π.ker) :
    (X ∈ LevelVertices π x N → cj s X ∈ LevelVertices π x N) ∧ (X ∈ LevelEdges π x N → cj s X ∈ LevelEdges π x N) := by
  have h := (hL hp Γ E π g n α β x H N ho).2.2.2 (s : E) X
  rw [cE_coe_eq_cj, cE_coe_eq_cj, mem_normaliser_iff_conj_eq.1 hs] at h
  exact ⟨h.1, h.2.1⟩
theorem compactSpace_ker_of_continuous {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] {π : E →* Γ} (h : Continuous π) : CompactSpace π.ker := by
  have : IsClosed (π.ker : Set E) := by
    rw [MonoidHom.coe_ker]; exact isClosed_singleton.preimage h
  exact isCompact_iff_compactSpace.1 this.isCompact
theorem invertedEdgeVanishes_of_levelTrees (hL : LevelTrees p) (h1 : OneCaseStatement p) (hK : LevelKernelGroupsProperty p) : InvertedEdgeVanishes p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N N' ho hle hn
  have := compactSpace_ker_of_continuous p H.2.1
  have hoN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono hle ho
  obtain ⟨a1, -, -, -, a5, a6, a7, a8, -, -, -, a12, -⟩ := h1 hp Γ E π g n α β x H N' ho
  refine ⟨?_, ?_, ?_⟩
  · rintro C ⟨s, hs, V1, V2, ⟨hC, hV1, hV2, hne, l1, l2⟩, e1, e2⟩
    obtain ⟨-, b2, b3, b4⟩ := a1 C (Or.inr (Or.inl hC))
    obtain ⟨W1, -, W2, -, -, -, -, hW⟩ := a5 C hC
    have k : ∀ W ∈ LevelVertices π x N', C ≤ W → W = W1 ∨ W = W2 := fun W hw hl => hW W hw (by rw [inf_eq_left.2 hl]; exact b2.ne')
    have e3 : cj s V2 = V1 := by
      have n3 : cj s V2 ≠ V2 := fun h => hne (cj_eq_cj_iff.1 (e2.trans h.symm))
      have := k _ ((conj_mem_levelVertices_and_levelEdges p hL hp H ho (hn hs) V2).1 hV2) (by rw [← e1]; exact cj_le_cj_iff.2 l2)
      have := k _ hV1 l1
      have := k _ hV2 l2
      grind
    have hCO : C ≤ Op p N := fun c hc => mem_proPResidual_of_conj_mul_mem hp hs (hle (b3 hc))
      (proPResidual_mono hle (a12 s C V1 V2 (hn hs) hC hV1 hV2 hne l1 l2 e2 e3 c hc))
    obtain ⟨m, hm, hm2⟩ := exists_pow_mem_of_isOpen₃ ho
    refine stabiliserImage_eq_proPResidual_iff.2 fun t ht => torsion_mem_proPResidual_of_pow_mem (hK hp Γ E π g n α β x H N hoN).1 hm ht.1 (hCO ?_)
    rw [← b4]; exact ⟨hm2 t, Subgroup.pow_mem _ ht.2 _⟩
  · intro X hX V hV hl hi t ht
    obtain ⟨-, b2, -, -⟩ := a1 X (Or.inr hX)
    have hV' := (conj_mem_levelVertices_and_levelEdges p hL hp H ho (hn ht.1) V).1 hV
    have hl' : X ≤ cj t V := by rw [← mem_normaliser_iff_conj_eq.1 ht.2]; exact cj_le_cj_iff.2 hl
    rw [mem_normaliser_iff_conj_eq]
    rcases hX with hX | hX
    · by_contra hne
      exact hi ⟨t, ht.1, V, cj t V, ⟨hX, hV, hV', fun h => hne h.symm, hl, hl'⟩, mem_normaliser_iff_conj_eq.1 ht.2, rfl⟩
    · obtain ⟨W, -, -, hW⟩ := a6 X hX
      rw [hW _ hV' (by rw [inf_eq_left.2 hl']; exact b2.ne'), hW _ hV (by rw [inf_eq_left.2 hl]; exact b2.ne')]
  · intro C hC
    obtain ⟨c, f, rfl⟩ := a8 C hC
    have h7 := (a7 c f).2
    have h8 := ((h1 hp Γ E π g n α β x H N hoN).2.2.2.2.2.2.1 c f).1
    convert h8 using 1
    have hO : Op p N' ≤ Op p N := proPResidual_mono hle
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
    · intro t ht
      have h9 : t ∈ (Cyc (f * x c * f⁻¹) ⊓ nz N') ⊔ Op p N' := h7 ▸ ⟨hn ht.1, ht.2⟩
      rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ (inf_le_right.trans (normaliser_le_normaliser_proPResidual N'))] at h9
      obtain ⟨u, hu, o, ho, rfl⟩ := h9
      exact Subgroup.mul_mem_sup ⟨hu.1, (N.mul_mem_cancel_right (proPResidual_le₂ N (hO ho))).1 ht.1⟩ (hO ho)
    · intro t ht
      refine Subgroup.mem_sup_left ⟨ht.2, ?_⟩
      have h9 : t ∈ (Cyc (f * x c * f⁻¹) ⊓ nz N') ⊔ Op p N' := Subgroup.mem_sup_left ⟨ht.1, hn ht.2⟩
      exact (h7 ▸ h9).2
end
end AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂

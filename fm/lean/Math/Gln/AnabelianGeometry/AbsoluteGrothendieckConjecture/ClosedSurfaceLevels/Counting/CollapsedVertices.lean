import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.VanishingFlags

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ba
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (Im_cj_eq_Op_iff stabiliserImage_eq_proPResidual_iff stabiliserImage_le Nq_eq_Op_of_Up isClosed_proPResidual₂ conj_mem_proPResidual proPResidual_le₂ proPResidual_le_stabiliserImage proPResidual_le_levelPreimage map_mem_proPResidual cE_Op_comm cE_cj_eq_cj_conjNormal)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (cE_coe_eq_cj cE_inf_distrib cE_eq_cE_iff cE_inv_cE cE_cE_inv cE_le_cE_iff conjNormal_mem_cE_iff cE_mul_left cE_one_left isOpen_cE cE_sup_distrib cj_Im_eq_Im_cj_cj)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (Im_cj_of_mem_nz cj_Op_comm cj_Op_of_mem_nz cj_inf_distrib cj_eq_cj_iff cj_inv_cj₂ cj_cj_inv₂ cj_le_cj_iff cj_mul_left cj_nz_comm cj_one_left cj_eq_self_of_mem)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (cj_sup_distrib coe_NE continuous_conjNormal_ker₂ mul_mul_inv_mem_conjSubgroup mem_extNormaliser_iff_conj_eq mem_proPResidual_iff mem_proPResidual_iff_map_eq_one mem_cE_iff mem_cj_iff mem_normaliser_iff_conj_eq mem_levelPreimage_iff mem_pre')
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (normaliser_le_normaliser_proPResidual conj_mem_of_mem_normaliser₂ levelPreimage_bot pre_cj_q_eq_cj_pre pre_closed levelPreimage_inf levelPreimage_inj levelPreimage_le_iff pre_leN levelPreimage_mono pre_nz levelPreimage_top)
end AbsoluteGrothendieck.ClosedGroupLevels.Ba
namespace AbsoluteGrothendieck.ClosedGroupLevels.Chain
end AbsoluteGrothendieck.ClosedGroupLevels.Chain
namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting
export _root_.AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂ (proPResidual_mono mem_proPResidual_of_coprime_pow_mem mem_of_pow_mem_of_index_eq_prime_pow compactSpace_ker_of_continuous exists_pow_mem_of_isOpen₃ mem_proPResidual_of_conj_mul_mem sq_eq_one_of_odd_order_inverts torsion_mem_proPResidual_of_pow_mem)
end AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting
namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (F1 G cb cu ed g1 i1 i2 i3 i4 i5 i6)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (k mk n1 pre q tb vt y α1 β1)
end AbsoluteGrothendieck.ClosedGroupLevels.Lv

namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem conj_mem_levelVertices_and_levelEdges₂ (hL : LevelTrees p) (hp : p ≠ 2) {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n : ℕ}
    {α β : Fin g → π.ker} {x : Fin n → π.ker} (H : IsClosedSurfaceWeightExtension p π α β x) {N : Subgroup π.ker}
    [Fact (HasFiniteProcyclicOrbit π N)] (ho : IsOpen (N : Set π.ker))
    {s : π.ker} (hs : s ∈ nz N) (X : Subgroup π.ker) :
    (X ∈ LevelVertices₂ π x N → cj s X ∈ LevelVertices₂ π x N) ∧ (X ∈ LevelEdges₂ π x N → cj s X ∈ LevelEdges₂ π x N) := by
  have h := (hL hp Γ E π g n α β x H N ho).2.2.2 (s : E) X
  rw [cE_coe_eq_cj, cE_coe_eq_cj, mem_normaliser_iff_conj_eq.1 hs] at h
  exact ⟨h.1, h.2.1⟩
theorem invertedEdgeVanishes_of_hypotheses (hL : LevelTrees p) (h1 : OneCaseStatement p) (hT : NormalizerModResidualNoPTorsion p) (hE : LevelNodeIffTree p) : InvertedEdgeVanishes p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N N' _ ho hle hn
  have := compactSpace_ker_of_continuous p H.2.1
  have hoN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono hle ho
  obtain ⟨a1, -, -, -, a5, a6, -, -, -, -, -, a12, -⟩ := h1 hp Γ E π g n α β x H N' ho
  refine ⟨?_, ?_, ?_⟩
  · rintro C ⟨s, hs, V1, V2, ⟨hC, hV1, hV2, hne, l1, l2⟩, e1, e2⟩
    obtain ⟨-, b2, b3, b4⟩ := a1 C (Or.inr (Or.inl hC))
    obtain ⟨W1, -, W2, -, -, -, -, hW⟩ := a5 C hC
    have k : ∀ W ∈ LevelVertices₂ π x N', C ≤ W → W = W1 ∨ W = W2 := fun W hw hl => hW W hw (by rw [inf_eq_left.2 hl]; exact b2.ne')
    have e3 : cj s V2 = V1 := by
      have n3 : cj s V2 ≠ V2 := fun h => hne (cj_eq_cj_iff.1 (e2.trans h.symm))
      have := k _ ((conj_mem_levelVertices_and_levelEdges₂ p hL hp H ho (hn hs) V2).1 hV2) (by rw [← e1]; exact cj_le_cj_iff.2 l2)
      have := k _ hV1 l1
      have := k _ hV2 l2
      grind
    have hCO : C ≤ Op p N := fun c hc => mem_proPResidual_of_conj_mul_mem hp hs (hle (b3 hc))
      (proPResidual_mono hle (a12 s C V1 V2 (hn hs) hC hV1 hV2 hne l1 l2 e2 e3 c hc))
    obtain ⟨m, hm, hm2⟩ := exists_pow_mem_of_isOpen₃ ho
    refine stabiliserImage_eq_proPResidual_iff.2 fun t ht => torsion_mem_proPResidual_of_pow_mem (hT hp Γ E π g n α β x H N hoN) hm ht.1 (hCO ?_)
    rw [← b4]; exact ⟨hm2 t, Subgroup.pow_mem _ ht.2 _⟩
  · intro X hX V hV hl hi t ht
    obtain ⟨-, b2, -, -⟩ := a1 X (Or.inr hX)
    have hV' := (conj_mem_levelVertices_and_levelEdges₂ p hL hp H ho (hn ht.1) V).1 hV
    have hl' : X ≤ cj t V := by rw [← mem_normaliser_iff_conj_eq.1 ht.2]; exact cj_le_cj_iff.2 hl
    rw [mem_normaliser_iff_conj_eq]
    rcases hX with hX | hX
    · by_contra hne
      exact hi ⟨t, ht.1, V, cj t V, ⟨hX, hV, hV', fun h => hne h.symm, hl, hl'⟩, mem_normaliser_iff_conj_eq.1 ht.2, rfl⟩
    · obtain ⟨W, -, -, hW⟩ := a6 X hX
      rw [hW _ hV' (by rw [inf_eq_left.2 hl']; exact b2.ne'), hW _ hV (by rw [inf_eq_left.2 hl]; exact b2.ne')]
  · intro C hC
    rw [(hE hp Γ E π g n α β x H N' ho).2.2.1] at hC
    exact hC.elim
end
end AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting

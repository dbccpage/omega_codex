import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.VertexGroups

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ba
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (Im_cj_eq_Op_iff stabiliserImage_eq_proPResidual_iff stabiliserImage_le Nq_eq_Op_of_Up isClosed_proPResidual₂ conj_mem_proPResidual proPResidual_le₂ proPResidual_le_stabiliserImage proPResidual_le_levelPreimage map_mem_proPResidual cE_Op_comm cE_cj_eq_cj_conjNormal)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (cE_coe_eq_cj cE_inf_distrib cE_eq_cE_iff cE_inv_cE cE_cE_inv cE_le_cE_iff conjNormal_mem_cE_iff cE_mul_left cE_one_left isOpen_cE cE_sup_distrib cj_Im_eq_Im_cj_cj)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (Im_cj_of_mem_nz cj_Op_comm cj_Op_of_mem_nz cj_inf_distrib cj_eq_cj_iff cj_inv_cj₂ cj_cj_inv₂ cj_le_cj_iff cj_mul_left cj_nz_comm cj_one_left cj_eq_self_of_mem)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (cj_sup_distrib coe_NE continuous_conjNormal_ker₂ mul_mul_inv_mem_conjSubgroup mem_extNormaliser_iff_conj_eq mem_proPResidual_iff mem_proPResidual_iff_map_eq_one mem_cE_iff mem_cj_iff mem_normaliser_iff_conj_eq mem_levelPreimage_iff mem_pre')
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (normaliser_le_normaliser_proPResidual conj_mem_of_mem_normaliser₂ levelPreimage_bot pre_cj_q_eq_cj_pre pre_closed levelPreimage_inf levelPreimage_inj levelPreimage_le_iff pre_leN levelPreimage_mono pre_nz levelPreimage_top)
end AbsoluteGrothendieck.ClosedGroupLevels.Ba
namespace AbsoluteGrothendieck.ClosedGroupLevels.Chain
end AbsoluteGrothendieck.ClosedGroupLevels.Chain
namespace AbsoluteGrothendieck.ClosedGroupLevels.Fd
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Fd (centraliserModProPResidual_le_normaliser fd_mem_nz fd_nz_closed)
end AbsoluteGrothendieck.ClosedGroupLevels.Fd
namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (F1 G cb cu ed g1 i1 i2 i3 i4 i5 i6)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (k mk n1 pre q tb vt y α1 β1)
end AbsoluteGrothendieck.ClosedGroupLevels.Lv

namespace AbsoluteGrothendieck.ClosedGroupLevels.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ClosedGroupLevels.Ba

variable {p : ℕ} [Fact p.Prime]

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N : Subgroup π.ker}

theorem conj_mem_levelEdges_of_mem_level {C : Subgroup π.ker} (h : C ∈ LevelEdges₂ π x N) {u : π.ker} (hu : u ∈ N) : cj u C ∈ LevelEdges₂ π x N := by
  obtain ⟨L, hL, e, f, rfl⟩ := h
  exact ⟨L, hL, e, L.q ⟨u, hu⟩ * f, by rw [cj_mul_left, pre_cj_q_eq_cj_pre]⟩
theorem conj_mem_levelCusps_of_mem_level {C : Subgroup π.ker} (h : C ∈ LevelCusps₂ π x N) {u : π.ker} (hu : u ∈ N) : cj u C ∈ LevelCusps₂ π x N := by
  obtain ⟨L, hL, e, f, rfl⟩ := h
  exact ⟨L, hL, e, L.q ⟨u, hu⟩ * f, by rw [cj_mul_left, pre_cj_q_eq_cj_pre]⟩

theorem fd_flag [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (h1 : LevelNodeIffTree p) (hp : p ≠ 2) {g : ℕ}
    {α β : Fin g → π.ker} (H : IsClosedSurfaceWeightExtension p π α β x) (hN : IsOpen (N : Set π.ker)) {V : Subgroup π.ker}
    (hV : V ∈ LevelVertices₂ π x N) : ∃ Y ∈ LevelFlags₂ π x N, Y ≤ V := by
  obtain ⟨C, hC, h⟩ := (h1 hp Γ E π g n α β x H N hN).2.2.2.1 V hV
  exact ⟨C, Or.inl hC, h⟩

end
end AbsoluteGrothendieck.ClosedGroupLevels.Fd

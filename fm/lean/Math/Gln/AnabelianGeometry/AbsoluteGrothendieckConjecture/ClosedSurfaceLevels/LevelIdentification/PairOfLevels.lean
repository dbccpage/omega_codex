import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.LevelGraphIdentification.LevelPairs

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ba
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (Im_cj_eq_Op_iff stabiliserImage_eq_proPResidual_iff stabiliserImage_le Nq_eq_Op_of_Up isClosed_proPResidual₂ conj_mem_proPResidual proPResidual_le₂ proPResidual_le_stabiliserImage proPResidual_le_levelPreimage map_mem_proPResidual cE_Op_comm cE_cj_eq_cj_conjNormal)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (cE_coe_eq_cj cE_inf_distrib cE_eq_cE_iff cE_inv_cE cE_cE_inv cE_le_cE_iff conjNormal_mem_cE_iff cE_mul_left cE_one_left isOpen_cE cE_sup_distrib cj_Im_eq_Im_cj_cj)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (Im_cj_of_mem_nz cj_Op_comm cj_Op_of_mem_nz cj_inf_distrib cj_eq_cj_iff cj_inv_cj₂ cj_cj_inv₂ cj_le_cj_iff cj_mul_left cj_nz_comm cj_one_left cj_eq_self_of_mem)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (cj_sup_distrib coe_NE continuous_conjNormal_ker₂ mul_mul_inv_mem_conjSubgroup mem_extNormaliser_iff_conj_eq mem_proPResidual_iff mem_proPResidual_iff_map_eq_one mem_cE_iff mem_cj_iff mem_normaliser_iff_conj_eq mem_levelPreimage_iff mem_pre')
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (normaliser_le_normaliser_proPResidual conj_mem_of_mem_normaliser₂ levelPreimage_bot pre_cj_q_eq_cj_pre pre_closed levelPreimage_inf levelPreimage_inj levelPreimage_le_iff pre_leN levelPreimage_mono pre_nz levelPreimage_top)
end AbsoluteGrothendieck.ClosedGroupLevels.Ba
namespace AbsoluteGrothendieck.ClosedGroupLevels.Chain
end AbsoluteGrothendieck.ClosedGroupLevels.Chain
namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Id (stabiliserImage_conj id_Im_ne id_Op_mono id_cc id_cc_symm id_cc_trans conjSubgroup_cyc id_closed id_cop id_cyc_bot id_cyc_inv id_invol)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Id (id_mem_Im id_mem_sup id_open id_pre_cyc id_pre_map id_pre_ne id_rel id_sub id_sub_eq id_sub_le)
end AbsoluteGrothendieck.ClosedGroupLevels.Id
namespace AbsoluteGrothendieck.ClosedGroupLevels.Id.Cx
end AbsoluteGrothendieck.ClosedGroupLevels.Id.Cx
namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (F1 G cb cu ed g1 i1 i2 i3 i4 i5 i6)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (k mk n1 pre q tb vt y α1 β1)
end AbsoluteGrothendieck.ClosedGroupLevels.Lv

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous procyclic_cuspElement_eq_inf cu_mem_of_isOpen)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

variable (π x N N') in
structure Cx : Prop where
  op : IsOpen (N' : Set π.ker)
  le : N' ≤ N
  nm : N ≤ nz N'
  cV : ∀ e ∈ ExtensionNormaliser π N', ∀ V ∈ LevelVertices₂ π x N', cE π e V ∈ LevelVertices₂ π x N'
  cEd : ∀ e ∈ ExtensionNormaliser π N', ∀ V ∈ LevelEdges₂ π x N', cE π e V ∈ LevelEdges₂ π x N'
  cCu : ∀ e ∈ ExtensionNormaliser π N', ∀ V ∈ LevelCusps₂ π x N', cE π e V ∈ LevelCusps₂ π x N'
  dis : Disjoint (LevelEdges₂ π x N') (LevelCusps₂ π x N')
  ed2 : ∀ C ∈ LevelEdges₂ π x N', ∃ V1 ∈ LevelVertices₂ π x N', ∃ V2 ∈ LevelVertices₂ π x N', V1 ≠ V2 ∧ C ≤ V1 ∧ C ≤ V2 ∧
    ∀ W ∈ LevelVertices₂ π x N', C ≤ W → W = V1 ∨ W = V2
  cu1 : ∀ C ∈ LevelCusps₂ π x N', ∃ V ∈ LevelVertices₂ π x N', C ≤ V ∧ ∀ W ∈ LevelVertices₂ π x N', C ≤ W → W = V
  dead : ∀ X ∈ LevelFlags₂ π x N', ∀ V ∈ LevelVertices₂ π x N', X ≤ V → Im p N X ≠ Op p N → N ⊓ nz X ≤ nz V
theorem levelPairProperties_of_isOpen (hL : LevelTrees p) (h1 : OneCaseStatement p) (hD : InvertedEdgeVanishes p) (hp : p ≠ 2) [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {g : ℕ} {α β : Fin g → π.ker} (hA : IsClosedSurfaceWeightExtension p π α β x) [Fact (HasFiniteProcyclicOrbit π N')]
    (ho : IsOpen (N' : Set π.ker)) (hle : N' ≤ N) (hn : N ≤ nz N') : Cx π x N N' := by
  obtain ⟨-, -, -, l⟩ := hL hp Γ E π g n α β x hA N' ho
  obtain ⟨a1, -, a3, -, a5, a6, -⟩ := h1 hp Γ E π g n α β x hA N' ho
  obtain ⟨d1, d2, -⟩ := hD hp Γ E π g n α β x hA N N' ho hle hn
  have ne : ∀ C ∈ LevelFlags₂ π x N', ∀ W : Subgroup π.ker, C ≤ W → C ⊓ W ≠ Op p N' := fun C hC W h => by
    rw [inf_eq_left.2 h]; exact (a1 C (Or.inr hC)).2.1.ne'
  refine ⟨ho, hle, hn, fun e he V h => ?_, fun e he V h => ?_, fun e he V h => ?_, a3, fun C hC => ?_, fun C hC => ?_,
    fun X hX V hV h hi => d2 X hX V hV h fun hI => hi (d1 X hI)⟩
  · have := (l e V).1 h; rwa [(mem_extNormaliser_iff_conj_eq π).1 he] at this
  · have := (l e V).2.1 h; rwa [(mem_extNormaliser_iff_conj_eq π).1 he] at this
  · have := (l e V).2.2 h; rwa [(mem_extNormaliser_iff_conj_eq π).1 he] at this
  · obtain ⟨V1, b1, V2, b2, b3, b4, b5, b6⟩ := a5 C hC
    exact ⟨V1, b1, V2, b2, b3, b4, b5, fun W hW h => b6 W hW (ne C (Or.inl hC) W h)⟩
  · obtain ⟨V1, b1, b2, b6⟩ := a6 C hC
    exact ⟨V1, b1, b2, fun W hW h => b6 W hW (ne C (Or.inr hC) W h)⟩
namespace Cx
variable (c : Cx π x N N')
include c
theorem id_cFg {e : E} (he : e ∈ ExtensionNormaliser π N') {X : Subgroup π.ker} (h : X ∈ LevelFlags₂ π x N') : cE π e X ∈ LevelFlags₂ π x N' :=
  h.imp (c.cEd e he X) (c.cCu e he X)
theorem conj_mem_levelVertices_of_pair {u : π.ker} (hu : u ∈ N) {X : Subgroup π.ker} (h : X ∈ LevelVertices₂ π x N') : cj u X ∈ LevelVertices₂ π x N' :=
  cE_coe_eq_cj π u X ▸ c.cV u ((coe_NE π).2 (c.nm hu)) X h
theorem conj_mem_levelEdges_of_pair {u : π.ker} (hu : u ∈ N) {X : Subgroup π.ker} (h : X ∈ LevelEdges₂ π x N') : cj u X ∈ LevelEdges₂ π x N' :=
  cE_coe_eq_cj π u X ▸ c.cEd u ((coe_NE π).2 (c.nm hu)) X h
theorem conj_mem_levelCusps_of_pair {u : π.ker} (hu : u ∈ N) {X : Subgroup π.ker} (h : X ∈ LevelCusps₂ π x N') : cj u X ∈ LevelCusps₂ π x N' :=
  cE_coe_eq_cj π u X ▸ c.cCu u ((coe_NE π).2 (c.nm hu)) X h
theorem conj_mem_levelFlags_of_pair {u : π.ker} (hu : u ∈ N) {X : Subgroup π.ker} (h : X ∈ LevelFlags₂ π x N') : cj u X ∈ LevelFlags₂ π x N' :=
  h.imp (c.conj_mem_levelEdges_of_pair hu) (c.conj_mem_levelCusps_of_pair hu)
theorem alive_conj_of_mem {u : π.ker} (hu : u ∈ N) {V : Subgroup π.ker} (h : HasNontrivialFlagStabiliser π x N N' V) : HasNontrivialFlagStabiliser π x N N' (cj u V) := by
  obtain ⟨h1, X, h2, h3, h4⟩ := h
  exact ⟨c.conj_mem_levelVertices_of_pair hu h1, cj u X, c.conj_mem_levelFlags_of_pair hu h2, cj_le_cj_iff.2 h3, id_Im_ne hu h4⟩
theorem exists_levelVertex_ge_of_mem_levelFlags {X : Subgroup π.ker} (h : X ∈ LevelFlags₂ π x N') : ∃ V ∈ LevelVertices₂ π x N', X ≤ V := by
  rcases h with h | h
  · obtain ⟨V, a, -, -, -, b, -⟩ := c.ed2 X h; exact ⟨V, a, b⟩
  · obtain ⟨V, a, b, -⟩ := c.cu1 X h; exact ⟨V, a, b⟩
theorem existsUnique_other_levelVertex₂ {C V : Subgroup π.ker} (h : C ∈ LevelEdges₂ π x N') (hV : V ∈ LevelVertices₂ π x N') (hle : C ≤ V) :
    ∃! W : Subgroup π.ker, W ∈ LevelVertices₂ π x N' ∧ C ≤ W ∧ W ≠ V := by
  obtain ⟨V1, a1, V2, a2, ne, b1, b2, u⟩ := c.ed2 C h
  rcases u V hV hle with rfl | rfl
  · exact ⟨V2, ⟨a2, b2, ne.symm⟩, fun W ⟨a, b, d⟩ => (u W a b).resolve_left d⟩
  · exact ⟨V1, ⟨a1, b1, ne⟩, fun W ⟨a, b, d⟩ => (u W a b).resolve_right d⟩
theorem id_Im_le {X V : Subgroup π.ker} (hX : X ∈ LevelFlags₂ π x N') (hV : V ∈ LevelVertices₂ π x N') (h : X ≤ V)
    (hi : Im p N X ≠ Op p N) : Im p N X ≤ Im p N V :=
  sup_le_sup_right (le_inf inf_le_left (c.dead X hX V hV h hi)) _
end Cx
end
end AbsoluteGrothendieck.ClosedGroupLevels.Id

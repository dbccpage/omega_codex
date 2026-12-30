import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.VertexMarkedGroup

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ba
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (Im_cj_eq_Op_iff stabiliserImage_eq_proPResidual_iff stabiliserImage_le Nq_eq_Op_of_Up isClosed_proPResidual₂ conj_mem_proPResidual proPResidual_le₂ proPResidual_le_stabiliserImage proPResidual_le_levelPreimage map_mem_proPResidual cE_Op_comm cE_cj_eq_cj_conjNormal)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (cE_coe_eq_cj cE_inf_distrib cE_eq_cE_iff cE_inv_cE cE_cE_inv cE_le_cE_iff conjNormal_mem_cE_iff cE_mul_left cE_one_left isOpen_cE cE_sup_distrib cj_Im_eq_Im_cj_cj)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (Im_cj_of_mem_nz cj_Op_comm cj_Op_of_mem_nz cj_inf_distrib cj_eq_cj_iff cj_inv_cj₂ cj_cj_inv₂ cj_le_cj_iff cj_mul_left cj_nz_comm cj_one_left cj_eq_self_of_mem)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (cj_sup_distrib coe_NE continuous_conjNormal_ker₂ mul_mul_inv_mem_conjSubgroup mem_extNormaliser_iff_conj_eq mem_proPResidual_iff mem_proPResidual_iff_map_eq_one mem_cE_iff mem_cj_iff mem_normaliser_iff_conj_eq mem_levelPreimage_iff mem_pre')
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (normaliser_le_normaliser_proPResidual conj_mem_of_mem_normaliser₂ levelPreimage_bot pre_cj_q_eq_cj_pre pre_closed levelPreimage_inf levelPreimage_inj levelPreimage_le_iff pre_leN levelPreimage_mono pre_nz levelPreimage_top)
end AbsoluteGrothendieck.ClosedGroupLevels.Ba
namespace AbsoluteGrothendieck.ClosedGroupLevels.Chain
end AbsoluteGrothendieck.ClosedGroupLevels.Chain
namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (F1 G cb cu ed g1 i1 i2 i3 i4 i5 i6)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (k mk n1 pre q tb vt y α1 β1)
end AbsoluteGrothendieck.ClosedGroupLevels.Lv
namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Tw (tw_NE_closed tw_Sd towerTransportTwoGroups vertexConjHom eq_vertexConjHom_of_coe_eq vertexConjHom_surjective tw_lift tw_open)
end AbsoluteGrothendieck.ClosedGroupLevels.Tw
namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw.tw_Sd
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Tw.tw_Sd (cl eq le mk op semi sj st)
end AbsoluteGrothendieck.ClosedGroupLevels.Tw.tw_Sd
namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw.IsMarkedVertexGroup
end AbsoluteGrothendieck.ClosedGroupLevels.Tw.IsMarkedVertexGroup

namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {n : ℕ}
  {x : Fin n → π.ker}

variable (x) in
structure IsMarkedVertexGroup (N V : Subgroup π.ker) {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (q : V →* D)
    (g1 : ℕ) {n1 : ℕ} (y : Fin n1 → D) (X : Fin n1 → Subgroup π.ker) (EU : Subgroup E) : Prop where
  pc : Continuous π
  qc : Continuous q
  qs : Function.Surjective q
  ker : ∀ d : V, q d = 1 ↔ (d : π.ker) ∈ Op p N
  pro : ProP p D
  mr : ∃ α β : Fin g1 → D, MarkSys p α β y
  fl : ∀ c : Fin n1, X c ∈ LevelFlags₂ π x N ∧ X c ≤ V ∧ ∀ d : V, (d : π.ker) ∈ X c ↔ q d ∈ Cyc (y c)
  ls : ∀ Y ∈ LevelFlags₂ π x N, Y ≤ V → ∃! c : Fin n1, ∃ a ∈ V, Y = cj a (X c)
  rk : HasCharacterRank p (Op p N) V (2 * g1 + n1 - 1)
  cl : IsClosed (V : Set π.ker)
  nV : N ⊓ nz V = V
  oV : Op p N ≤ V
  tr : ∀ (e : E), ∀ Y ∈ LevelFlags₂ π x N, cE π e Y ∈ LevelFlags₂ π x (cE π e N)
  nF : ∀ Y ∈ LevelFlags₂ π x N, N ⊓ nz Y = Y
  eo : IsOpen (EU : Set E)
  em : ∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ N
  en : EU ≤ MarkedGraphOfGroups.ExtensionNormaliser π N
  no : IsOpen (MarkedGraphOfGroups.ExtensionNormaliser π N : Set E)

variable {N V : Subgroup π.ker} {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {q : V →* D} {g1 n1 : ℕ} {y : Fin n1 → D}
  {X : Fin n1 → Subgroup π.ker} {EU : Subgroup E} {KK : Type} [Field KK] [Algebra (Qb p) KK]
variable {N2 V2 : Subgroup π.ker} {D2 : Type} [Group D2] [TopologicalSpace D2] [IsTopologicalGroup D2] [CompactSpace D2] [T2Space D2]
  [TotallyDisconnectedSpace D2] {q2 : V2 →* D2} {g2 n2 : ℕ} {y2 : Fin n2 → D2}
  {X2 : Fin n2 → Subgroup π.ker} {EU2 : Subgroup E} {KK2 : Type} [Field KK2] [Algebra (Qb p) KK2]

theorem IsMarkedVertexGroup.cpt (H : IsMarkedVertexGroup x N V q g1 y X EU) : CompactSpace V :=
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p H.pc
  isCompact_iff_compactSpace.1 H.cl.isCompact
theorem IsMarkedVertexGroup.isClosed_vertex_stabiliser (H : IsMarkedVertexGroup x N V q g1 y X EU) : IsClosed (Sv π N V : Set E) :=
  ((MarkedGraphOfGroups.ExtensionNormaliser π N).isClosed_of_isOpen H.no).inter (tw_NE_closed H.cl)

theorem tw_phi (H : IsMarkedVertexGroup x N V q g1 y X EU) (H2 : IsMarkedVertexGroup x N2 V2 q2 g2 y2 X2 EU2) {e : E} (hN : N2 = cE π e N)
    (hV : V2 = cE π e V) : ∃ φ : D ≃* D2, Continuous φ ∧ ∀ u : V, φ (q u) = q2 (vertexConjHom hV u) := by
  have := H.cpt
  have hk : ∀ u : V, q u = 1 ↔ q2 (vertexConjHom hV u) = 1 := fun u => by
    rw [H.ker, H2.ker, hN, ← cE_Op_comm]; exact (conjNormal_mem_cE_iff π e).symm
  obtain ⟨ψ, hψ⟩ := tw_lift H.qs (q2.comp (vertexConjHom hV)) fun u => (hk u).1
  have hb : Function.Bijective ψ := by
    refine ⟨(injective_iff_map_eq_one ψ).2 fun d hd => ?_, fun w => ?_⟩
    · obtain ⟨u, rfl⟩ := H.qs d
      exact (hk u).2 ((hψ u).symm.trans hd)
    · obtain ⟨u2, rfl⟩ := H2.qs w
      obtain ⟨u, rfl⟩ := vertexConjHom_surjective hV u2
      exact ⟨q u, hψ u⟩
  refine ⟨MulEquiv.ofBijective ψ hb, ?_, hψ⟩
  rw [(H.qc.isClosedMap.isQuotientMap H.qc H.qs).continuous_iff]
  have : (MulEquiv.ofBijective ψ hb) ∘ q = q2 ∘ vertexConjHom hV := funext hψ
  rw [this]
  exact H2.qc.comp (((continuous_conjNormal_ker₂ π e).comp continuous_subtype_val).subtype_mk _)

end
end AbsoluteGrothendieck.ClosedGroupLevels.Tw

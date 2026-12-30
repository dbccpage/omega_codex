import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.OpenImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Levels.EulerCharacteristic

namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (card_locallyConstant_characters_eq conj_cyc_inf_sup_proPResidual mem_cu_iff_exists_pre mem_ed_iff_exists_pre mem_edges_union_cusps_iff mem_vt_iff_exists_pre)
end AbsoluteGrothendieck.ClosedGroupLevels.Lv

namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} [CompactSpace π.ker]
  {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} {N N2 : Subgroup π.ker}
variable {L : Lv x N}

theorem isGoodRigidPresentation_of_level (hp : p ≠ 2) (h : LIs π L) : IsGoodRigidPresentation p L.α1 L.β1 L.y L.G :=
  ⟨hp, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

theorem preimage_procyclic_eq_sup (h : LIs π L) (u : N) : L.pre (Cyc (L.q u)) = Cyc (u : π.ker) ⊔ Op p N := by
  have hN := N.isClosed_of_isOpen h.1
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN.isCompact
  refine le_antisymm (fun a ha => ?_) (sup_le (procyclic_le_of_isClosed₄ (pre_closed L hN h.2.1.1
    (Subgroup.isClosed_topologicalClosure _)) ((mem_pre' L u).2 (self_mem_procyclic _))) (proPResidual_le_levelPreimage L h.2.1 _))
  obtain ⟨ha, h2⟩ := (mem_levelPreimage_iff L).1 ha
  rw [← procyclic_map_of_continuous L.q h.2.1.1] at h2
  obtain ⟨d, hd, h2⟩ := h2
  rw [← mul_inv_cancel_left (d : π.ker) a]
  exact Subgroup.mul_mem_sup (CuspGroups₂.grp_map_mem N.subtype continuous_subtype_val hd)
    ((mem_proPResidual_iff_map_eq_one h.2.1 (d⁻¹ * ⟨a, ha⟩)).2 (by rw [map_mul, map_inv, h2, inv_mul_cancel]))

theorem rank_preimage_vertexGroup (h : LIs π L) (v : Fin (L.G.r + 1)) :
    HasCharacterRank p (Op p N) (L.pre (L.G.D v)) (2 * L.G.gv v + L.G.nv v - 1) := by
  obtain ⟨s1, s2, -⟩ := h.2.2.2.2.2.2.1.1.1 v
  have : CompactSpace (L.pre (L.G.D v)) := isCompact_iff_compactSpace.1
    (pre_closed L (N.isClosed_of_isOpen h.1) h.2.1.1 s1).isCompact
  let r : L.pre (L.G.D v) →* L.G.D v := (L.q.comp (Subgroup.inclusion (pre_leN L _))).codRestrict _
    fun d => (mem_pre' L _).1 d.2
  have hr : Continuous r := (h.2.1.1.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have hs : Function.Surjective r := fun d => by
    obtain ⟨u, hu⟩ := h.2.1.2.1 d
    exact ⟨⟨u, (mem_pre' L u).2 (hu ▸ d.2)⟩, Subtype.ext hu⟩
  have hk : ∀ d : L.pre (L.G.D v), (d : π.ker) ∈ Op p N ↔ r d = 1 := fun d =>
    (mem_proPResidual_iff_map_eq_one h.2.1 ⟨d, pre_leN L _ d.2⟩).trans ⟨fun a => Subtype.ext a, fun a => congrArg Subtype.val a⟩
  rw [HasCharacterRank, ← ProfiniteSurfaceGroupLocal.ProLQuotients.gr_mark_count p _ _ _ s2]
  exact card_locallyConstant_characters_eq r hr hs _ hk

theorem isOpen_map_subgroupOf_level₂ (h : LIs π L) {U : Subgroup π.ker} (hU : IsOpen (U : Set π.ker)) :
    IsOpen (((U.subgroupOf N).map L.q : Subgroup L.F1) : Set L.F1) := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen h.1).isCompact
  refine (h.2.1.1.isClosedMap.isQuotientMap h.2.1.1 h.2.1.2.1).isOpen_preimage.1 ?_
  exact Subgroup.isOpen_mono (Subgroup.le_comap_map L.q (U.subgroupOf N)) (hU.preimage continuous_subtype_val)
end
end AbsoluteGrothendieck.ClosedGroupLevels.Lv

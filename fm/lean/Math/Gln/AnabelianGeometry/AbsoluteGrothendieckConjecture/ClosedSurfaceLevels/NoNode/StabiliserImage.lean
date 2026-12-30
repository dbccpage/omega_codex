import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.NoNode.StabiliserImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Main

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
namespace AbsoluteGrothendieck.ClosedGroupLevels.NoNodeCase
export _root_.AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers (isClosed_extensionNormaliser arithmetic_action_stabiliser_image_field continuous_of_isLocallyConstant_action₂ surfaceType_of_conjCyc_generators isClosed_map_inf_normaliser continuous_induced_conjugation_action isClosed_ker_of_continuous isLocallyConstant_action_of_open_stabilisers maxCyc_map_of_continuous_mulEquiv exists_induced_mulAut_action exists_place_moved_to place_moves_symm)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers (place_moves_trans isClosed_normaliser_of_isClosed₂ isOpen_range_levelVertexStabiliser exists_open_subgroup_fixing_conjCyc_class)
end AbsoluteGrothendieck.ClosedGroupLevels.NoNodeCase

namespace AbsoluteGrothendieck.ClosedGroupLevels.NoNodeCase
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ClosedGroupLevels.Ba AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem vertexImageHasNoNode_of_no_node (hQ : Quo_Cut p) (hL : LevelTrees p) (h1 : OneCaseStatement p) (_hK : LevelKernelGroupsStatement p) (hT : TwistedConjugationAction p)
    (_hD : InvertedEdgeVanishes p) (hF : Fld_Cut p) (hE : Eq_Cut p) (hNS : TowerGroupHasNoNode₂ p) : VertexImageHasNoNode p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N N' _ _ ho hle hn L hI V' hA D hD c hc hY
  rintro ⟨S, hS⟩
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_ker_of_continuous H.2.1).isCompact
  have hoN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono hle ho
  have hNc := N.isClosed_of_isOpen hoN
  obtain ⟨a1, -, -, -, -, -, -, -, -, -, -, -, -, r, V, de, -, a2, -⟩ := h1 hp Γ E π g n α β x H N' ho
  obtain ⟨l1, -, -, l2⟩ := hL hp Γ E π g n α β x H N' ho
  obtain ⟨-, EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q1, -, -, -, -, -, -, -, q2, ⟨q3, q4, -⟩, -⟩ :=
    hQ hp Γ E π g n α β x H N hoN
  obtain ⟨⟨KK, _, _, ac, hTw⟩, -⟩ := hT hp Γ E π g n α β x H N' ho V' hA.1
  have hVc := (a1 V' (Or.inl hA.1)).1
  obtain ⟨h, γ, m, ρ, al, z, X, a, f1, -, f3, f4, f5, f6, -, -, f9⟩ :=
    hF hp Γ E π g n α β x H N N' ho hle hn V' hA.1 KK ac hTw L.F1 L.q hI.2.1
  have hal : 1 ≤ al := by
    obtain ⟨X', x1, x2, x3⟩ := hA.2
    obtain ⟨j, ⟨s, hs, rfl⟩, -⟩ := f1.2 X' x1 x2
    obtain ⟨i, -⟩ := (f4 j).1 fun e => x3 ((Im_cj_eq_Op_iff (Subgroup.le_normalizer hs.1) _).2 e)
    exact i.pos
  obtain ⟨g1, g2, g3⟩ := f9 hal
  obtain ⟨w, w1, w2, w3, LL, _, _, i, af, hGT, b1, b2⟩ :=
    g3 ((hE hp Γ E π g n α β x H N N' ho hle hn).2.2.1 V' _ γ m ρ al z X a hA.1 f1 f3 f4 hal f5 f6 g1) D hD
  have hoff : ∀ (j : Fin al) (t : D), (c : L.F1) ∉ Cyc ((t * w j * t⁻¹ : D) : L.F1) := by
    intro j t hm
    obtain ⟨u, hu, e⟩ : (t : L.F1) ∈ ((N ⊓ nz V').subgroupOf N).map L.q := hD ▸ t.2
    obtain ⟨x1, x2, x3⟩ := f1.1 (a j)
    have y1 : cj (u : π.ker) (X (a j)) ∈ LevelFlags₂ π x N' := by
      have := l2 ((u : π.ker) : E) (X (a j))
      rw [cE_coe_eq_cj, cE_coe_eq_cj, mem_normaliser_iff_conj_eq.1 (hn u.2)] at this
      exact x1.imp this.2.1 this.2.2
    have hz : (z (a j) : π.ker) ∈ nz (X (a j)) :=
      (show (z (a j) : π.ker) ∈ N ⊓ nz V' ⊓ nz (X (a j)) from x3 ▸ Subgroup.mem_sup_left (self_mem_cyc₃ _)).2
    refine hY _ y1 (by rw [← mem_normaliser_iff_conj_eq.1 hu.2]; exact cj_le_cj_iff.2 x2) ?_
    have hT := isClosed_map_inf_normaliser hNc (a1 _ (Or.inr y1)).1 hI.2.1.1
    have hle2 : Cyc ((t * w j * t⁻¹ : D) : L.F1) ≤ ((N ⊓ nz (cj (u : π.ker) (X (a j)))).subgroupOf N).map L.q := by
      refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ?_) hT
      refine ⟨u * ⟨z (a j), (z (a j)).2.1⟩ * u⁻¹,
        Subgroup.mem_subgroupOf.2 (Subgroup.mem_inf.2 ⟨SetLike.coe_mem _, ?_⟩), ?_⟩
      · rw [← cj_nz_comm]
        exact mul_mul_inv_mem_conjSubgroup _ hz
      · rw [map_mul, map_mul, map_inv, e, ← w1 j _ rfl]
        rfl
    intro s hs
    obtain ⟨hsN, hs2⟩ := (mem_levelPreimage_iff L).1 hs
    obtain ⟨v, hv, ev⟩ := hle2 (cyc_le_cyc_of_mem hm hs2)
    have : (v : π.ker)⁻¹ * s ∈ Op p N := (mem_proPResidual_iff_map_eq_one hI.2.1 (v⁻¹ * ⟨s, hsN⟩)).2 (by
      rw [map_mul, map_inv, ev, inv_mul_cancel])
    simpa [Im] using Subgroup.mul_mem_sup (show (v : π.ker) ∈ N ⊓ nz (cj (u : π.ker) (X (a j))) from hv) this
  rcases Nat.lt_or_ge 2 (2 * γ + al) with h3 | h3
  swap
  · refine hoff ⟨0, hal⟩ 1 ?_
    rw [one_mul, inv_one, mul_one, ← (w2 (le_antisymm h3 g2)).2]
    exact c.2
  obtain ⟨α1, β1, w', hM, hw'⟩ := w3 h3
  have hDc : IsClosed (D : Set L.F1) := hD ▸ isClosed_map_inf_normaliser hNc hVc hI.2.1.1
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc.isCompact
  have hcy : ∀ d : D, Cyc (d : L.F1) = (Cyc d).map D.subtype := fun d =>
    CuspGroups₂.grp_cyc_map D.subtype continuous_subtype_val d
  obtain ⟨c1, c2⟩ := isOpen_range_levelVertexStabiliser H.1 H.2.1 H.2.2.1 q3 l1 hVc (fun u hu => (q4 u).2 (hle hu)) V fun e he => by
    have := (l2 e V').1 hA.1
    rw [(mem_extNormaliser_iff_conj_eq π).1 he] at this
    exact (a2 _ this).exists
  have : CompactSpace (EU ⊓ Sv π N' V' : Subgroup E) := isCompact_iff_compactSpace.1 c1.isCompact
  have hi : Function.Injective af :=
    (injective_iff_map_eq_one af).2 fun f h => (Subgroup.mem_bot).1 ((hGT.2.1 f).1 h)
  obtain ⟨Φ, κ, k1, k2, k3⟩ := arithmetic_action_stabiliser_image_field H.2.1 hn q2 q4 c2 hD hTw.1 hTw.2.1 i af hi b1 b2
  refine hNS hp D γ al α1 β1 w' LL af _ _ Φ κ
    (InertiaProjectiveLifting.SectionConsequences.proP_ind p D.subtype Topology.IsInducing.subtypeVal hI.2.2.1) hM (surfaceType_of_conjCyc_generators hGT hw') k1 k2 c hc ?_
    ⟨S, fun d => ?_⟩
  · rintro ⟨j, t, ht⟩
    obtain ⟨s, hs⟩ := hw' j
    rw [cyc_conj_eq_cyc_conj t hs] at ht
    refine hoff j (t * s) ?_
    rw [hcy, show t * s * w j * (t * s)⁻¹ = t * (s * w j * s⁻¹) * t⁻¹ by group]
    exact ⟨c, ht, rfl⟩
  · obtain ⟨u, u', e1, e2, e3⟩ := k3 d c
    obtain ⟨s, hs, t, ht⟩ := hS d ⟨q2 d.2.1, d.2.2⟩ u u' e1 e2
    rw [e3, hcy, hcy] at ht
    exact ⟨s, hs, t, Subgroup.map_injective D.subtype_injective ht⟩

theorem vertexImageHasNoNode_of_levelKernelGroups (hQ : Quo_Cut p) (hL : LevelTrees p) (h1 : OneCaseStatement p) (hK : LevelKernelGroupsStatement p) (hT : TwistedConjugationAction p)
    (hD : InvertedEdgeVanishes p) (hF : Fld_Cut p) (hE : Eq_Cut p) : VertexImageHasNoNode p :=
  vertexImageHasNoNode_of_no_node p hQ hL h1 hK hT hD hF hE (LevelTreeComparison.levelComparison_NS_holds p)

end
end AbsoluteGrothendieck.ClosedGroupLevels.NoNodeCase

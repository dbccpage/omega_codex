import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.TowerExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Towers.LevelVertices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Levels.Nodes

namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Tw (map_mem_normaliser_iff_comap surfaceType_comp_of_conjCyc crossedProductExtension_action_semilinear)
end AbsoluteGrothendieck.ClosedGroupLevels.Tw
namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw.tw_Sd
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Tw.tw_Sd (so)
end AbsoluteGrothendieck.ClosedGroupLevels.Tw.tw_Sd

namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {n : ℕ}
  {x : Fin n → π.ker}

theorem hasMarkedTowerAction_of_mem_levelVertices₂ (hQ : Quo_Cut p) (hL : LevelTrees p) (h1 : OneCaseStatement p) (hNod : NodalSurfaceGroup.NodalTheoremClosed p) (hPl : ProPCurveIsomorphisms.Plc_Cut p)
    (hp : p ≠ 2) {g : ℕ} {α β : Fin g → π.ker} (hA : IsClosedSurfaceWeightExtension p π α β x) {N V : Subgroup π.ker}
    (hN : IsOpen (N : Set π.ker)) (hV : V ∈ LevelVertices₂ π x N) : HasMarkedTowerAction₂ x N V := by
  have : Fact (HasFiniteProcyclicOrbit π N) := ⟨by obtain ⟨L0, h0, -⟩ := hV; exact Lv.nd_of_lIs h0⟩
  obtain ⟨no, EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, g1, n1, α1, β1, y, cb, tb, en, hQ, hLst, hImg, hH, hFin⟩ :=
    hQ hp Γ E π g n α β x hA N hN
  obtain ⟨ε, hε⟩ := CurveSurfaceGroup.exists_compatible_primitiveRoots p (Qb p)
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hH.2.1
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hA.2.1
  obtain rfl : n1 = 0 := hH.2.2.2.2.1.1
  obtain rfl : y = NodalSurfaceGroup.nl π1.ker := Subsingleton.elim _ _
  obtain ⟨k, G, -, hG, hR, hNd, -, eo, -, hv, C, h, hC⟩ := hNod hp Γ1 E1 π1 g1 _ _ ε
    ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1.2, hH.2.2.2.2.2.1, hH.2.2.2.2.2.2⟩ (by
      obtain ⟨z, z1, z2⟩ := Lv.exists_node_of_hasFiniteProcyclicOrbit hN Fact.out hQ.2.2.2.2.2.2.2.2.2
      exact ⟨z, z1, (hFin z).1 z2⟩) hε
  obtain ⟨q1, hm, q3, q4, q5, q6, q7, q8, q9, hq⟩ := id hQ
  let L : Lv x N :=
    { F1 := π1.ker, q := q, g1 := g1, n1 := 0, α1 := α1, β1 := β1, y := NodalSurfaceGroup.nl π1.ker, cb := cb, tb := tb, k := k, G := G }
  have hI : LIs π L := ⟨hN, hq, hH.2.2.2.1, hLst, hImg, hH.2.2.2.2.1, hG, hR, fun z a b => (hFin z).trans (hNd z a b)⟩
  obtain ⟨-, -, l3, l4⟩ := hL hp Γ E π g n α β x hA N hN
  obtain ⟨-, e1, e2, e3⟩ := l3 L hI
  have o1 := (h1 hp Γ E π g n α β x hA N hN).1
  obtain ⟨v, f, rfl⟩ : V ∈ L.vt := e1 ▸ hV
  obtain ⟨u, rfl⟩ := hq.2.1 f
  have hV0 : L.pre (G.D v) ∈ LevelVertices₂ π x N := e1 ▸ ⟨v, 1, by rw [cj_one_left]⟩
  refine HasMarkedTowerAction₂.conj (V := L.pre (G.D v)) ?_ (f := u⁻¹) (N.inv_mem u.2) ?_ (o1 _ (Or.inl hV)).1
    (o1 _ (Or.inl hV)).2.2.2 (o1 _ (Or.inl hV)).2.1.le
  swap
  · rw [cE_coe_eq_cj]; exact (cj_inv_cj₂ _ _).symm.trans (congrArg _ (pre_cj_q_eq_cj_pre L u _).symm)
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 (hG.1.1 v).1.isCompact
  have H := isMarkedVertexGroup_preimage L hp hA.2.1 hI (by rw [e2, e3]; rfl) v (o1 _ (Or.inl hV0)).1 (o1 _ (Or.inl hV0)).2.2.2
    (fun e Y hY => hY.imp (l4 e Y).2.1 (l4 e Y).2.2) (fun Y hY => (o1 Y (Or.inr hY)).2.2.2) q1 hm en no
  have hGT := surfaceType_comp_of_conjCyc hPl (C v) (hC v) hε ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    (z := G.z v) (G.ev v) fun c => by
      obtain ⟨d, hd, h⟩ := (hG.1.1 v).2.2 c
      have k1 := CuspedSurfaceGroupWeights.CuspGroups₂.grp_cyc_map (G.D v).subtype continuous_subtype_val
      refine ⟨⟨d, hd⟩⁻¹, Subgroup.map_injective (G.D v).subtype_injective ?_⟩
      rw [← k1, ← k1]
      change Cyc (G.y _) = Cyc (d⁻¹ * (G.z v c : π1.ker) * d⁻¹⁻¹)
      rw [procyclic_conj_eq_conj_procyclic, h, procyclic_conj_eq_conj_procyclic, cj_inv_cj₂]
  let B : Subgroup E := ((MarkedGraphOfGroups.E1 G).comap Q).map EU.subtype
  have hB : IsOpen (B : Set E) := q1.isOpenEmbedding_subtypeVal.isOpenMap _ (eo.preimage q6)
  have hBE : B ≤ EU := Subgroup.map_subtype_le _
  have hBm : ∀ d : EU, (d : E) ∈ B ↔ Q d ∈ MarkedGraphOfGroups.E1 G := fun d => Subgroup.mem_map_iff_mem EU.subtype_injective
  let m : (B ⊓ Sv π N (L.pre (G.D v)) : Subgroup E) →* MarkedGraphOfGroups.VertexStabiliser₂ G v :=
    (Q.comp (Subgroup.inclusion (inf_le_left.trans hBE))).codRestrict _ fun d =>
      ⟨(hBm ⟨d, hBE d.2.1⟩).1 d.2.1, (map_mem_normaliser_iff_comap hQ _ ⟨d, hBE d.2.1⟩).2 d.2.2.2⟩
  have hVB : ∀ a : L.pre (G.D v), ((a : π.ker) : E) ∈ B := fun a => (hBm ⟨_, (H.vS a).1⟩).2 (by
    rw [q9 ⟨a, H.marked_vertex_le_level a.2⟩ _ rfl]
    exact Subgroup.mem_iInf.2 fun _ => Subgroup.mem_sup_right (q _).2)
  have c7 := (hC v).2.2.2.2.2.2.1
  refine ⟨G.D v, _, _, inferInstance, inferInstance, inferInstance, inferInstance, _, _, _, _, _, EU, _, _, _, _, B,
    (C v).Φ.comp m, H, hGT, hB, ⟨fun d hd => ⟨hBE hd.1, hd.2⟩, (B.isClosed_of_isOpen hB).inter H.isClosed_vertex_stabiliser,
      Subgroup.isOpen_mono ?_ (tw_open (π := π1) (S := ⊤) q4 isClosed_univ eo ?_), fun w => ?_, fun d => crossedProductExtension_action_semilinear (hC v) (m d) (q8 ⟨d, hBE d.2.1⟩),
      fun w => (c7 w).preimage ((q6.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _), fun a d hd => ?_⟩, hVB⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨e', he', h2⟩ : π1 e ∈ (MarkedGraphOfGroups.VertexStabiliser₂ G v).map π1 := (hv v).1 ▸ ⟨e, he.1, rfl⟩
    obtain ⟨d, rfl⟩ := q7 e'
    exact ⟨d, ⟨(hBm d).2 he'.1, en d.2, (map_mem_normaliser_iff_comap hQ _ d).1 he'.2⟩, (q8 d).symm.trans (congrArg Subtype.val h2)⟩
  · rw [← Subgroup.map_map, Subgroup.map_top_of_surjective _ q5, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact q3
  · obtain ⟨a, rfl⟩ := H.qs w
    exact ⟨a, rfl, hVB a, (H.vS a).2⟩
  · exact congrArg (C v).Φ (Subtype.ext (q9 ⟨a, H.marked_vertex_le_level a.2⟩ _ hd))

theorem tw_of (hT : towerTransportTwoGroups p) (hNod : NodalSurfaceGroup.NodalTheoremClosed p) (hPl : ProPCurveIsomorphisms.Plc_Cut p) (hQ : Quo_Cut p) (hL : LevelTrees p)
    (h1 : OneCaseStatement p) : TwistedConjugationAction p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA N _ hN V hV
  obtain ⟨D, _, _, _, _, _, _, q, g1, n1, y, X, EU, K0, _, _, af, B, Φ, H, hG, hB, hS, hVB⟩ :=
    hasMarkedTowerAction_of_mem_levelVertices₂ hQ hL h1 hNod hPl hp hA hN hV
  refine ⟨⟨K0, _, _, tw_ex hT hp H hG hB hS hVB⟩, fun KK _ _ ac h => ⟨tw_ker hT hp H hS.so h, ?_⟩⟩
  intro e N2 V2 KK2 _ _ ac2 hN2 hV2 h2
  obtain ⟨D2, _, _, _, _, _, _, q2, g2, n2, y2, X2, EU2, K2, _, _, af2, B2, Φ2, H2, -, -, hS2, -⟩ :=
    hasMarkedTowerAction_of_mem_levelVertices₂ (N := N2) (V := V2) hQ hL h1 hNod hPl hp hA (hN2 ▸ isOpen_cE π e hN)
      (by rw [hN2, hV2]; exact ((hL hp Γ E π g n α β x hA N hN).2.2.2 e V).1 hV)
  exact tw_trans hT hp H H2 hS.so hS2.so h h2 hN2 hV2

end
end AbsoluteGrothendieck.ClosedGroupLevels.Tw

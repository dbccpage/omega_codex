import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.NoNode.ArithmeticAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionConsequences.Section

namespace AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isClosed_map_inf_normaliser {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] {N Y : Subgroup F}
    (hN : IsClosed (N : Set F)) (hY : IsClosed (Y : Set F)) {F1 : Type} [Group F1] [TopologicalSpace F1] [T2Space F1]
    {q : N →* F1} (hq : Continuous q) : IsClosed ((((N ⊓ nz Y).subgroupOf N).map q : Subgroup F1) : Set F1) := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN.isCompact
  rw [Subgroup.coe_map]
  exact (((hN.inter (isClosed_normaliser_of_isClosed₂ hY)).preimage continuous_subtype_val).isCompact.image hq).isClosed

theorem vertexImageHasNoNode_of_towerGroup (hQ : Quo_Cut p) (hL : LevelTrees p) (h1 : OneCaseStatement p) (_hK : LevelKernelGroupsProperty p) (hT : TwistedConjugationAction p)
    (_hD : InvertedEdgeVanishes p) (hF : Fld_Cut p) (hE : Eq_Cut p) (hNS : TowerGroupHasNoNode₂ p) : VertexImageHasNoNode p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N N' ho hle hn L hI V' hA D hD c hc hY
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
    have y1 : cj (u : π.ker) (X (a j)) ∈ LevelFlags π x N' := by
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

end
end AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers

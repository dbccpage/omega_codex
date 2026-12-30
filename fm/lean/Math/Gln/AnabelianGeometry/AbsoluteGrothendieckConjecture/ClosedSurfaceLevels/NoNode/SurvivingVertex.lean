import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.NoNode.StabiliserImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.OpenSubgroupQuotient

namespace AbsoluteGrothendieck.ClosedGroupLevels.NoNodeCase
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_alive_vertex_of_dichotomy (hNu : QuotientGenusAndHomologyAction p) (hQ : Quo_Cut p) (hL : LevelTrees p) (h1 : OneCaseStatement p) (hT : TwistedConjugationAction p)
    (hF : TowerQuotientByStabiliser p) (hDi : VertexStabilizerImageDichotomy p) (hNS : TowerGroupHasNoNode p) : Alv_Cut p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N N' hNd _ ho hle hn
  refine (hDi hp Γ E π g n α β x H N N' ho hle hn).resolve_right ?_
  rintro ⟨hna, V', hV, hIm, hnum⟩
  obtain ⟨F1, _, _, _, _, _, _, q, c, hq, hc, S, hS⟩ := hNd.out
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_ker_of_continuous H.2.1).isCompact
  have hoN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono hle ho
  have hNc := N.isClosed_of_isOpen hoN
  obtain ⟨a1, -, -, -, -, -, -, -, -, -, -, -, -, r, V, de, -, a2, -⟩ := h1 hp Γ E π g n α β x H N' ho
  obtain ⟨l1, -, -, l2⟩ := hL hp Γ E π g n α β x H N' ho
  obtain ⟨-, EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q1, -, -, -, -, -, -, -, q2, ⟨q3, q4, -⟩, -⟩ :=
    hQ hp Γ E π g n α β x H N hoN
  obtain ⟨⟨KK, _, _, ac, hTw⟩, -⟩ := hT hp Γ E π g n α β x H N' ho V' hV
  have hVc := (a1 V' (Or.inl hV)).1
  obtain ⟨h, γ, m, ρ, al, z, X, a, f1, -, -, f4, f5, -, -, -, -, -, f9⟩ :=
    hF hp Γ E π g n α β x H N N' ho hle hn V' hV KK ac hTw F1 q hq
  obtain rfl : al = 0 := by
    by_contra h0
    have i : Fin al := ⟨0, Nat.pos_of_ne_zero h0⟩
    exact hna V' ⟨hV, X (a i), (f1.1 _).1, (f1.1 _).2.1, (f4 _).2 ⟨i, rfl⟩⟩
  obtain ⟨D, hD⟩ : ∃ D : Subgroup F1, D = ((N ⊓ nz V').subgroupOf N).map q := ⟨_, rfl⟩
  obtain ⟨w, -, -, LL, _, _, i, af, hGT, b1, b2⟩ := f9 D hD
  have hq' : ∀ u : N, q u ∈ D := fun u => by
    have h2 : Im p N V' ≤ (D.comap q).map N.subtype := sup_le
      (fun f hf => ⟨⟨f, hf.1⟩, (hD ▸ ⟨⟨f, hf.1⟩, hf, rfl⟩ : q ⟨f, hf.1⟩ ∈ D), rfl⟩) fun f hf => ⟨⟨f, proPResidual_le₂ N hf⟩, by
        rw [SetLike.mem_coe, Subgroup.mem_comap, (mem_proPResidual_iff_map_eq_one hq ⟨f, proPResidual_le₂ N hf⟩).1 hf]; exact one_mem _, rfl⟩
    obtain ⟨v, hv, e⟩ := h2 (hIm.ge u.2)
    rwa [show v = u from Subtype.ext e] at hv
  have hall : ∀ f : F1, f ∈ D := fun f => by
    obtain ⟨u, rfl⟩ := hq.2.1 f
    exact hq' u
  have hDc : IsClosed (D : Set F1) := hD ▸ isClosed_map_inf_normaliser hNc hVc hq.1
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc.isCompact
  have hqD : ProfiniteSurfaceGroupLocal.Up p N (q.codRestrict D hq') := ⟨hq.1.subtype_mk _, fun d => (hq.2.1 d).imp fun u e => Subtype.ext e,
    fun u => Subtype.ext_iff.trans (hq.2.2 u)⟩
  obtain ⟨⟨g1, α1, β1, hM⟩, n2⟩ := hNu π.ker g n α β x N D _ H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.1 hoN hqD
  obtain rfl : g1 = γ := by
    have e1 := (n2 g1 0 α1 β1 _ hM).1
    have e2 := hnum _ γ m z X f1 f5
    omega
  have hcy : ∀ d : D, Cyc (d : F1) = (Cyc d).map D.subtype := fun d =>
    CuspGroups₂.grp_cyc_map D.subtype continuous_subtype_val d
  obtain ⟨c1, c2⟩ := isOpen_range_levelVertexStabiliser H.1 H.2.1 H.2.2.1 q3 l1 hVc (fun u hu => (q4 u).2 (hle hu)) V fun e he => by
    have := (l2 e V').1 hV
    rw [(mem_extNormaliser_iff_conj_eq π).1 he] at this
    exact (a2 _ this).exists
  have : CompactSpace (EU ⊓ Sv π N' V' : Subgroup E) := isCompact_iff_compactSpace.1 c1.isCompact
  have hi : Function.Injective af :=
    (injective_iff_map_eq_one af).2 fun f h => (Subgroup.mem_bot).1 ((hGT.2.1 f).1 h)
  obtain ⟨Φ, κ, k1, k2, k3⟩ := arithmetic_action_stabiliser_image_field H.2.1 hn q2 q4 c2 hD hTw.1 hTw.2.1 i af hi b1 b2
  refine hNS hp D g1 0 α1 β1 w LL af _ _ Φ κ ((AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients.gr_up p π.ker N hoN).2 D _ hqD).1 ⟨rfl, hM.2⟩ hGT k1 k2
    ⟨c, hall c⟩ ⟨fun e => hc.1 (congrArg Subtype.val e), fun c' h2 => ?_⟩ (fun ⟨j, _⟩ => j.elim0)
    ⟨S.image fun s => ⟨s, hall s⟩, fun d => ?_⟩
  · have h3 := Subgroup.map_mono (f := D.subtype) h2
    rw [← hcy, ← hcy] at h3
    have h4 := hc.2 _ h3
    rw [hcy c', show Cyc c = _ from hcy ⟨c, hall c⟩] at h4
    exact (Subgroup.map_le_map_iff_of_injective D.subtype_injective).1 h4
  · obtain ⟨u, u', e1, e2, e3⟩ := k3 d ⟨c, hall c⟩
    obtain ⟨s, hs, t, ht⟩ := hS d (q2 d.2.1) u u' e1 e2
    refine ⟨⟨s, hall s⟩, Finset.mem_image_of_mem _ hs, ⟨t, hall t⟩, Subgroup.map_injective D.subtype_injective ?_⟩
    rw [← hcy, ← hcy, ← e3]
    exact ht

end
end AbsoluteGrothendieck.ClosedGroupLevels.NoNodeCase

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.LevelExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.EdgesDeterminedByEnds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Levels.Naturality

namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (exists_flag_at_vertex₂ map_cj_mulEquiv conj_flagGroup_le_conj_vertexGroup conj_originFlagGroup_eq_conj_edgeGroup)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} [CompactSpace π.ker]
  {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} {N N2 : Subgroup π.ker}
variable {e : E} {L : Lv x N} {L2 : Lv x N2}

theorem conj_mem_vertices_edges_cusps (hp : p ≠ 2) (h : LIs π L) (h2 : LIs π L2) (hN : N2 = cE π e N) (X : Subgroup π.ker) :
    (X ∈ L.vt → cE π e X ∈ L2.vt) ∧ (X ∈ L.ed → cE π e X ∈ L2.ed) ∧ (X ∈ L.cu → cE π e X ∈ L2.cu) := by
  obtain ⟨κ, hκ⟩ := exists_mulEquiv_lift_conjNormal h.1 h.2.1 h2.2.1 hN
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨v, f, rfl⟩
    obtain ⟨b, rfl⟩ := exists_flag_at_vertex₂ h.2.2.2.2.2.2.1.1 v
    obtain ⟨u, I, hI⟩ := exists_graphIso_natural_of_levels hp h h2 hκ
    obtain ⟨b', f', -, h3, -⟩ := exists_flag_conj_of_natural h.2.2.2.2.2.1.1 h2.2.2.2.2.2.1.1 hI b
    exact ⟨_, κ f * f', by rw [← hκ.pre, map_cj_mulEquiv, h3, cj_mul_left]⟩
  · rintro ⟨i, f, rfl⟩
    obtain ⟨i', h3⟩ := exists_edge_conj_image h h2 hκ i
    obtain ⟨f', h4⟩ := conjCyc_iff_exists_conj_eq.1 h3
    exact ⟨i', κ f * f', by rw [← hκ.pre, map_cj_mulEquiv, procyclic_map_of_continuous _ hκ.2.1, cj_mul_left, ← h4]; rfl⟩
  · rintro ⟨j, -⟩
    exact (j.cast h.2.2.2.2.2.1.1).elim0

theorem exists_level_conj₂ (hQ : Quo_Cut p) (hp : p ≠ 2) (H : IsClosedSurfaceWeightExtension p π α β x) (hN : IsOpen (N : Set π.ker)) (h : HasFiniteProcyclicOrbit π N)
    (e : E) : ∃ L : Lv x (cE π e N), LIs π L := by
  have hN2 := isOpen_cE π e hN
  obtain ⟨-, EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, g1, n1, α1, β1, y, cb, tb, -, h1, h2, h3, h4, h5⟩ :=
    hQ hp Γ E π g n α β x H _ hN2
  have : CompactSpace π1.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π1 h4.2.1
  obtain rfl : n1 = 0 := h4.2.2.2.2.1.1
  obtain rfl : y = NodalSurfaceGroup.nl π1.ker := funext fun j => j.elim0
  obtain ⟨z, z1, z2⟩ := exists_node_of_conj_level hN h rfl h1.2.2.2.2.2.2.2.2.2
  obtain ⟨m, G, -, t1, t2, t3, -⟩ := NodalSurfaceGroup.treeWithCharacterAction_holds p hp Γ1 E1 π1 g1 _ _ ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1,
    h4.2.2.2.2.1.2, ⟨⊤, isOpen_univ, fun a _ _ => h4.2.2.2.2.2.1 a⟩, h4.2.2.2.2.2.2⟩ ⟨z, z1, (h5 z).1 z2⟩
  exact ⟨⟨π1.ker, q, g1, 0, α1, β1, NodalSurfaceGroup.nl π1.ker, cb, tb, m, G⟩,
    hN2, h1.2.2.2.2.2.2.2.2.2, h4.2.2.2.1, h2, h3, h4.2.2.2.2.1, t1, t2, fun z a b => (h5 z).trans (t3 z a b)⟩

variable (p) in
theorem levelTrees_of_proP_extension (hQ : Quo_Cut p) : LevelTrees p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N hF hN
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π H.2.1
  refine ⟨(hQ hp Γ E π g n α β x H N hN).1, ?_, fun L h => ?_, fun e X => ?_⟩
  · have := exists_level_conj₂ hQ hp H hN hF.out 1
    rwa [cE_one_left] at this
  · have K : ∀ (L' : Lv x N) (X : Subgroup π.ker), LIs π L' → _ := fun L' X h' => by
      have := conj_mem_vertices_edges_cusps hp h' h (cE_one_left π N).symm X
      rw [cE_one_left] at this
      exact this
    exact ⟨Nq_eq_Op_of_Up h.2.1, Set.ext fun X => ⟨fun a => ⟨L, h, a⟩, fun ⟨L', h', a⟩ => (K L' X h').1 a⟩,
      Set.ext fun X => ⟨fun a => ⟨L, h, a⟩, fun ⟨L', h', a⟩ => (K L' X h').2.1 a⟩,
      Set.ext fun X => ⟨fun a => ⟨L, h, a⟩, fun ⟨L', h', a⟩ => (K L' X h').2.2 a⟩⟩
  · obtain ⟨L2, h2⟩ := exists_level_conj₂ hQ hp H hN hF.out e
    exact ⟨fun ⟨L, h, a⟩ => ⟨L2, h2, (conj_mem_vertices_edges_cusps hp h h2 rfl X).1 a⟩,
      fun ⟨L, h, a⟩ => ⟨L2, h2, (conj_mem_vertices_edges_cusps hp h h2 rfl X).2.1 a⟩,
      fun ⟨L, h, a⟩ => ⟨L2, h2, (conj_mem_vertices_edges_cusps hp h h2 rfl X).2.2 a⟩⟩

variable (p) in
theorem levelNodeIffTree_of_proP_extension (hQ : Quo_Cut p) : LevelNodeIffTree p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N hN
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π H.2.1
  have ex : HasFiniteProcyclicOrbit π N → ∃ L : Lv x N, LIs π L := fun h => by
    have := exists_level_conj₂ hQ hp H hN h 1
    rwa [cE_one_left] at this
  refine ⟨⟨fun h => ?_, fun ⟨_, L, h, _⟩ => nd_of_lIs h⟩, ⟨fun h => ?_, fun ⟨_, L, h, _⟩ => nd_of_lIs h⟩,
    Set.eq_empty_of_forall_notMem fun _ ⟨L, h, j, _⟩ => (j.cast h.2.2.2.2.2.1.1).elim0, ?_, fun e h => ?_⟩
  · obtain ⟨L, h⟩ := ex h
    exact ⟨_, L, h, 0, 1, rfl⟩
  · obtain ⟨L, h⟩ := ex h
    obtain ⟨e, -⟩ := exists_edge_at_vertex₂ h 0
    exact ⟨_, L, h, e, 1, rfl⟩
  · rintro _ ⟨L, h, v, f, rfl⟩
    have hS := h.2.2.2.2.2.2.1.1
    obtain ⟨e, _ | _, rfl⟩ := exists_edge_at_vertex₂ h v
    · refine ⟨_, ⟨L, h, e, f * (L.G.t e)⁻¹, rfl⟩, levelPreimage_mono L ?_⟩
      rw [← conj_originFlagGroup_eq_conj_edgeGroup hS, inv_mul_cancel_right]
      exact conj_flagGroup_le_conj_vertexGroup hS _ f
    · exact ⟨_, ⟨L, h, e, f, rfl⟩, levelPreimage_mono L (conj_flagGroup_le_conj_vertexGroup hS (Sum.inl (e, true)) f)⟩
  · obtain ⟨L, h⟩ := exists_level_conj₂ hQ hp H hN h e
    exact nd_of_lIs h
end
end AbsoluteGrothendieck.ClosedGroupLevels.Lv

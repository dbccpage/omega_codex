import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.ConjugationNaturality

namespace AbsoluteGrothendieck.LevelTreeComparison.Lv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section
theorem map_cj_mulEquiv {F F' : Type} [Group F] [Group F'] (κ : F ≃* F') (f : F) (D : Subgroup F) :
    (cj f D).map κ.toMonoidHom = cj (κ f) (D.map κ.toMonoidHom) := by
  rw [cj, cj, Subgroup.map_map, Subgroup.map_map]; congr 1; ext a; simp
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} [CompactSpace π.ker]
  {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} {N N2 : Subgroup π.ker}
variable {e : E} {L : Lv x N} {L2 : Lv x N2}

theorem exists_flag_at_vertex₂ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n}
    {y : Fin n → F} (h : G.Str p y) (v : Fin (G.r + 1)) : ∃ b : GraphFlag k n, G.vx b = v :=
  ⟨_, (G.ev v ⟨0, (h.1 v).2.1.1⟩).2⟩

theorem extConj_mem_vertices_edges_cusps (hPs : Pres_Cut p) (h0 : GraphOfGroupsFunctoriality p) (hp : p ≠ 2) (H : IsMarkedProfiniteSurfaceExtension p π α β x) (h : L.IsProPLevelWithTree π) (h2 : L2.IsProPLevelWithTree π)
    (hN : N2 = cE π e N) (X : Subgroup π.ker) :
    (X ∈ L.vt → cE π e X ∈ L2.vt) ∧ (X ∈ L.ed → cE π e X ∈ L2.ed) ∧ (X ∈ L.cu → cE π e X ∈ L2.cu) := by
  obtain ⟨κ, k⟩ := exists_isInducedByConj h h2 hN
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨v, f, rfl⟩
    obtain ⟨b, rfl⟩ := exists_flag_at_vertex₂ h.2.2.2.2.2.2.1.1 v
    obtain ⟨b', f', -, h3, -⟩ := level_tree_conj_naturality hPs h0 hp H h h2 k b
    exact ⟨_, κ f * f', by rw [← k.pre, map_cj_mulEquiv, h3, cj_mul_left]⟩
  · rintro ⟨i, f, rfl⟩
    obtain ⟨i', h3⟩ := exists_conjCyc_edge_map hp H h h2 k i
    obtain ⟨f', h4⟩ := conjCyc_iff_exists_conj_eq.1 h3
    exact ⟨i', κ f * f', by rw [← k.pre, map_cj_mulEquiv, procyclic_map_of_continuous _ k.2.1, cj_mul_left, ← h4]; rfl⟩
  · rintro ⟨j, f, rfl⟩
    obtain ⟨s, -, h3⟩ := exists_injective_cusp_map_cyclotomic_power hp H h h2 k
    obtain ⟨f', h4⟩ := h3 j
    have h5 := Cyc_conj_eq_cj f'⁻¹ (κ (L.y j))
    rw [inv_inv, cyc_eq_of_padicPower_unit h4] at h5
    exact ⟨s j, κ f * f', by rw [← k.pre, map_cj_mulEquiv, procyclic_map_of_continuous _ k.2.1, cj_mul_left, h5, cj_cj_inv₂]; rfl⟩

variable (p) in
theorem levelTrees_of_markedTreeAction (hPs : Pres_Cut p) (h0 : GraphOfGroupsFunctoriality p) (hT : MarkedTreeAction p) (hQ : Quo_Cut p) : LevelTrees p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x H
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π H.2.1
  have ex : ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ L : Lv x N, L.IsProPLevelWithTree π := fun N hN => by
    obtain ⟨-, EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, g1, n1, α1, β1, y, cb, tb, -, h1, h2, h3, h4, h5⟩ :=
      hQ hp Γ E π g n α β x H N hN
    have : CompactSpace π1.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π1 h4.2.1
    obtain ⟨k, G, t1, t2, t3, -⟩ := hT hp Γ1 E1 π1 g1 n1 α1 β1 y h4
    exact ⟨{ F1 := π1.ker, q := q, g1 := g1, n1 := n1, α1 := α1, β1 := β1, y := y, cb := cb, tb := tb, k := k, G := G },
      hN, h1.2.2.2.2.2.2.2.2.2, h4.2.2.2.1, h2, h3, h4.2.2.2.2.1, t1, t2, fun z a b => (h5 z).trans (t3 z a b)⟩
  intro N hN
  refine ⟨(hQ hp Γ E π g n α β x H N hN).1, ex N hN, fun L h => ?_, fun e X => ?_⟩
  · have k : ∀ (L' : Lv x N) (X : Subgroup π.ker), L'.IsProPLevelWithTree π → _ := fun L' X h' => by
      have := extConj_mem_vertices_edges_cusps hPs h0 hp H h' h (cE_one_left π N).symm X
      rw [cE_one_left] at this
      exact this
    exact ⟨Nq_eq_Op_of_Up h.2.1, Set.ext fun X => ⟨fun a => ⟨L, h, a⟩, fun ⟨L', h', a⟩ => (k L' X h').1 a⟩,
      Set.ext fun X => ⟨fun a => ⟨L, h, a⟩, fun ⟨L', h', a⟩ => (k L' X h').2.1 a⟩,
      Set.ext fun X => ⟨fun a => ⟨L, h, a⟩, fun ⟨L', h', a⟩ => (k L' X h').2.2 a⟩⟩
  · obtain ⟨L2, h2⟩ := ex _ (isOpen_cE π e hN)
    exact ⟨fun ⟨L, h, a⟩ => ⟨L2, h2, (extConj_mem_vertices_edges_cusps hPs h0 hp H h h2 rfl X).1 a⟩,
      fun ⟨L, h, a⟩ => ⟨L2, h2, (extConj_mem_vertices_edges_cusps hPs h0 hp H h h2 rfl X).2.1 a⟩,
      fun ⟨L, h, a⟩ => ⟨L2, h2, (extConj_mem_vertices_edges_cusps hPs h0 hp H h h2 rfl X).2.2 a⟩⟩
end
end AbsoluteGrothendieck.LevelTreeComparison.Lv

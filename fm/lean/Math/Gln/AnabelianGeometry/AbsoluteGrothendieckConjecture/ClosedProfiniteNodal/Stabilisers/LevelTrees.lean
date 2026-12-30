import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.LevelTreesNaturality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Stabilisers.CorrespondingGraphs

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.LevelTreeComparison AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.Lv AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
open AbsoluteGrothendieck.ClosedGroupLevels (LIs)
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag IsPadicPower₄ as_symm_cont cyc_eq_of_padicPower_unit as_max as_cusp)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ Γ' : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [Group E'] [TopologicalSpace E']
  [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π : E →* Γ} {π' : E' →* Γ'}
  [CompactSpace π.ker] [CompactSpace π'.ker] {n : ℕ} {x : Fin n → π.ker} {x' : Fin n → π'.ker}
  {N : Subgroup π.ker} {N2 : Subgroup π'.ker} {Θ : E ≃* E'} {φ : π.ker ≃* π'.ker} {L : Lv x N} {L2 : Lv x' N2}
  {κ : L.F1 ≃* L2.F1}

theorem st_ledge (hΘ : ∀ y : π.ker, (φ y : E') = Θ y) (h : LIs π L) (h2 : LIs π' L2)
    (k : st_K φ L L2 κ) (i : Fin L.k) : ∃ i' : Fin L2.k, ConjCyc (L2.G.c i') (κ (L.G.c i)) := by
  obtain ⟨h3, h4⟩ := h.2.2.2.2.2.2.1.2.1.1 i
  refine (h2.2.2.2.2.2.2.2.2 _ (as_max κ k.2.2.1 h3) ?_).1
    (st_finN hΘ k ((h.2.2.2.2.2.2.2.2 _ h3 h4).2 ⟨i, UniformWeights₂.conjCyc_refl₂ _⟩))
  rintro ⟨c, -⟩
  have h5 := c.pos
  have h6 := h2.2.2.2.2.2.1.1
  omega

theorem exists_level_vertexGroup_map_eq_conj (hp : p ≠ 2) (hΘ : ∀ y : π.ker, (φ y : E') = Θ y) (h : LIs π L) (h2 : LIs π' L2)
    (k : st_K φ L L2 κ) (v : Fin (L.G.r + 1)) : ∃ (w : Fin (L2.G.r + 1)) (f : L2.F1),
      (L.G.D v).map κ.toMonoidHom = cj f (L2.G.D w) :=
  exists_vertexGroup_map_eq_conj_of_edges_conj hp h.2.2.1 h.2.2.2.2.2.1 h2.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1 k.2.2.1 (st_ledge hΘ h h2 k)
    (fun i => by
      obtain ⟨i', hi⟩ := st_ledge (st_th_symm hΘ) h2 h (st_K_symm k) i
      exact ⟨i', UniformWeights₂.conjCyc_symm₂ (by simpa using ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (κ : L.F1 →* L2.F1) k.2.2.1 hi)⟩) v

theorem st_move (hp : p ≠ 2) (hΘ : ∀ y : π.ker, (φ y : E') = Θ y) (hφ : Continuous φ)
    (hL : ∃ W : Subgroup π'.ker, W ∈ ClosedGroupLevels.LevelVertices₂ π' x' N2) (hN : N2 = N.map φ.toMonoidHom) (X : Subgroup π.ker) :
    (X ∈ ClosedGroupLevels.LevelVertices₂ π x N → X.map φ.toMonoidHom ∈ ClosedGroupLevels.LevelVertices₂ π' x' N2) ∧
      (X ∈ ClosedGroupLevels.LevelEdges₂ π x N → X.map φ.toMonoidHom ∈ ClosedGroupLevels.LevelEdges₂ π' x' N2) := by
  obtain ⟨-, L2, h2, -⟩ := hL
  have ho := h2.1
  refine ⟨?_, ?_⟩
  · rintro ⟨L, h, v, f, rfl⟩
    obtain ⟨κ, k⟩ := st_kap (L := L) (L2 := L2) hφ h.1 ho h.2.1 h2.2.1 hN
    obtain ⟨b', f', h3⟩ := exists_level_vertexGroup_map_eq_conj hp hΘ h h2 k v
    exact ⟨L2, h2, _, κ f * f', by rw [← st_K_pre k, map_cj_mulEquiv, h3, cj_mul_left]⟩
  · rintro ⟨L, h, i, f, rfl⟩
    obtain ⟨κ, k⟩ := st_kap (L := L) (L2 := L2) hφ h.1 ho h.2.1 h2.2.1 hN
    obtain ⟨i', h3⟩ := st_ledge hΘ h h2 k i
    obtain ⟨f', h4⟩ := conjCyc_iff_exists_conj_eq.1 h3
    exact ⟨L2, h2, i', κ f * f', by rw [← st_K_pre k, map_cj_mulEquiv, procyclic_map_of_continuous _ k.2.2.1, cj_mul_left, ← h4]; rfl⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem

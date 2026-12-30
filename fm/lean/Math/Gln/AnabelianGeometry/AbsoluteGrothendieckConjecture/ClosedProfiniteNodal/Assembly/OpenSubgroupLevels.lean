import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.GraphOfGroupsAssembly.TheoremFromChain

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalAlternative
open AbsoluteGrothendieck.ProfiniteNodalTheorem AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain AbsoluteGrothendieck.ProfiniteNodalTheorem.GraphOfGroupsLevels
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension IsQuotE)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im HasCharacterRank Sv cE)
open AbsoluteGrothendieck.ClosedGroupLevels (LevelVertices₂ LevelEdges₂ LevelCusps₂ LevelFlags₂ Tw HasFiniteProcyclicOrbit)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
  {π : E →* Γ} {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker}

omit [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] in
theorem as_A (h : HasCofinalNodeLevels p π α β x) : ClosedGroupLevels.IsClosedSurfaceWeightExtension p π α β x :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1.1, h.2.2.2.2.2.2.2⟩

theorem fact_nd_of_isOpen (h : LevelProperties₂ p) (hp : p ≠ 2) (hA : HasCofinalNodeLevels p π α β x) {N : Subgroup π.ker} (hN : IsOpen (N : Set π.ker)) :
    Fact (HasFiniteProcyclicOrbit π N) := by
  have hc := hA.2.2.2.2.2.2.1.2
  obtain ⟨U, -, u1, u2⟩ := hc ⊤ isOpen_univ
  have := Fact.mk u2
  exact ⟨h.below hp Γ E π g n α β x (as_A hA) hc ⊤ N hN le_top (h.nodeAboveLevel₂ hp Γ E π g n α β x (as_A hA) ⊤ U u1.1 le_top
    (fun a _ => (mem_normaliser_iff_conjugate_eq a U).2 (conjSubgroup_eq_self_of_normal a (ProfiniteSurfaceGroupLocal.TowerChain.as_normal p u1))) (h.f hp Γ E π g n α β x (as_A hA) hc U u1.1))⟩

theorem as_in (h : LevelProperties₂ p) : In p where
  lvl := fun hp Γ E _ _ _ _ _ _ π g n α β x hA N hN => have := fact_nd_of_isOpen h hp hA hN; h.lvl hp Γ E π g n α β x (as_A hA) N hN
  one := fun hp Γ E _ _ _ _ _ _ π g n α β x hA N hN => have := fact_nd_of_isOpen h hp hA hN; h.one hp Γ E π g n α β x (as_A hA) N hN
  tw := fun hp Γ E _ _ _ _ _ _ π g n α β x hA N hN => have := fact_nd_of_isOpen h hp hA hN; h.tw hp Γ E π g n α β x (as_A hA) N hN
  cmp := fun hp Γ E _ _ _ _ _ _ π g n α β x hA N N' hN hl =>
    have := fact_nd_of_isOpen h hp hA hN; have := fact_nd_of_isOpen h hp hA (Subgroup.isOpen_mono hl hN); h.cmp hp Γ E π g n α β x (as_A hA) N N' hN hl
  levelTowerInclusion₂ := fun hp Γ E _ _ _ _ _ _ π g n α β x hA N N' V V' hN hl =>
    have := fact_nd_of_isOpen h hp hA hN; have := fact_nd_of_isOpen h hp hA (Subgroup.isOpen_mono hl hN); h.towerComparison₅ hp Γ E π g n α β x (as_A hA) N N' V V' hN hl
  rh := fun hp Γ E _ _ _ _ _ _ π g n α β x hA N N' V' hN hl =>
    have := fact_nd_of_isOpen h hp hA hN; have := fact_nd_of_isOpen h hp hA (Subgroup.isOpen_mono hl hN); h.rh hp Γ E π g n α β x (as_A hA) N N' V' hN hl
  un := fun hp Γ E _ _ _ _ _ _ π g n α β x hA N N' hN hl =>
    have := fact_nd_of_isOpen h hp hA hN; have := fact_nd_of_isOpen h hp hA (Subgroup.isOpen_mono hl hN); h.un hp Γ E π g n α β x (as_A hA) N N' hN hl
  f := fun hp Γ E _ _ _ _ _ _ π g n α β x hA N hN => have := fact_nd_of_isOpen h hp hA hN; h.f hp Γ E π g n α β x (as_A hA) hA.2.2.2.2.2.2.1.2 N hN
  edge₄ := fun hp Γ E _ _ _ _ _ _ π g n α β x hA N hN => (h.nde hp Γ E π g n α β x (as_A hA) N hN).2.1.1 (fact_nd_of_isOpen h hp hA hN).out

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalAlternative

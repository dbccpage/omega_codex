import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.AlternativeStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.MarkedExtension.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Levels.Nodes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Statement

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalAlternative
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_either (hI : CompleteCurveLocalTheorem₂.LocalTheoremClosedSurfaceGroup p) (hN : ClosedNodalTheoremCofinalNodes p) (hB : ClosedNodalConverse p) (hQ : ClosedGroupLevels.Quo_Cut p)
    (hE : ClosedGroupLevels.LevelNodeIffTree p) : SmoothCurveOrGraphOfGroups p := by
  intro hp Γ E _ _ _ _ _ _ π g α β hb hW h2
  have ⟨a1, a2, a3, a4, a5⟩ := hb
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p a2
  have H : ClosedGroupLevels.IsClosedSurfaceWeightExtension p π α β (nl π.ker) := ⟨a1, a2, a3, rfl, by omega, a5, ⟨⊤, isOpen_univ, fun e _ => h2 e⟩, hW⟩
  have I := hI hp Γ E π g a1 a2 a3 a4
  have no : ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π (nl π.ker) g True →
      ¬ ∃ (k : ℕ) (G : MarkedGraphOfGroups.CuspidalGraphOfGroups π.ker k 0), LeglessNodalConclusion p π g G := fun h ⟨k, G, hG⟩ => by
    obtain ⟨-, -, -, -, hc⟩ := I.2 h
    obtain ⟨U, -, u1, EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, c1, -, c2⟩ := hc ⊤ isOpen_univ
    have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p c1.2.2.2.1
    have h3 := (hE hp Γ E π g 0 α β _ H U u1.1).1.2 ⟨_, (((hB hp Γ E π g α β k G hb hG).2 U u1).1 _).2 ⟨0, 1, rfl⟩⟩
    obtain ⟨z, z1, z2⟩ := ClosedGroupLevels.Lv.exists_node_of_hasFiniteProcyclicOrbit u1.1 h3 c1.2.2.2.2.2.2.2.2.2
    exact c2 z z1 (fun ⟨j, _⟩ => j.elim0)
      ((LevelTreeComparison.MaximalProPQuotient.finiteOrbit_iff_of_proP_quotient p ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds a2 u1.1 (fun e _ => NodalCurveGraphOfGroups.mem_normalizer_of_normal u1 e) c1 z).1 z2)
  by_cases hc : ClosedGroupLevels.HoldsOnCofinalNormalSubgroups π
  · obtain ⟨k, G, h, -⟩ := hN hp Γ E π g α β H hc
    exact Or.inr ⟨⟨k, G, h⟩, fun h1 => no h1 ⟨k, G, h⟩⟩
  have h1 : ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π (nl π.ker) g True := I.1 ⟨α, β, a5, h2, fun N hN => by
    obtain ⟨N0, h0⟩ := not_forall.1 hc
    obtain ⟨n1, n2⟩ := Classical.not_imp.1 h0
    obtain ⟨U, u1, u2⟩ := exists_le_nml_of_isOpen (π := π) (N := N ⊓ N0) (hN.inter n1)
    obtain ⟨-, EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, g1, m, α1, β1, y, cb, tb, -, c1, -, -, c2, c3⟩ :=
      hQ hp Γ E π g 0 α β _ H U u2.1
    have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p c1.2.2.2.1
    exact ⟨U, u1.trans inf_le_left, u2, EU, Γ1, E1, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      π1, Q, q, c1, c2.2.2.2.2.2.2, fun z z1 _ z2 => n2 ⟨U, u1.trans inf_le_right, u2, π1.ker, _, _, inferInstance,
        inferInstance, inferInstance, inferInstance, q, z, c1.2.2.2.2.2.2.2.2.2, z1, (c3 z).2 z2⟩⟩⟩
  exact Or.inl ⟨h1, no h1⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalAlternative

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.NodalTheorems.FromWeightsAndCircles
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Alternatives

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
variable {p : ℕ} [Fact p.Prime]

theorem smoothXorCofinalNodes_of_equivalenceWithoutWeights (hI : EquivalenceWithoutWeights p) : SmoothXorCofinalNodes p := by
  intro hp Γ E _ _ _ _ _ _ π g α β hb hW h1
  have ⟨a1, a2, a3, a4, a5⟩ := hb
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p a2
  have no : ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π (nl π.ker) g True → ¬ ClosedGroupLevels.HoldsOnCofinalNormalSubgroups π := fun h hc => by
    have h2 := ((ProfiniteSurfaceLocalTheorem.converse_weight_condition p hp Γ E π g a1 a2 a3 a4 h).2.1 α β a5)
    obtain ⟨k, G, hG, -⟩ := ClosedProfiniteNodalTheorem.closedNodalTheoremCofinalNodes_holds p hp Γ E π g α β
      ⟨a1, a2, a3, rfl, by omega, a5, ⟨⊤, isOpen_univ, fun e _ => h2 e⟩, hW⟩ hc
    rcases ClosedProfiniteNodalTheorem.smoothCurveOrGraphOfGroups_holds p hp Γ E π g α β hb hW h2 with k1 | k1
    · exact k1.2 ⟨k, G, hG⟩
    · exact k1.2 h
  by_cases hc : ClosedGroupLevels.HoldsOnCofinalNormalSubgroups π
  · exact Or.inr ⟨hc, fun h => no h hc⟩
  refine Or.inl ⟨(hI hp Γ E π g a1 a2 a3 a4).1 ⟨α, β, a5, h1, fun N hN => ?_⟩, hc⟩
  obtain ⟨N0, h0⟩ := not_forall.1 hc
  obtain ⟨n1, n2⟩ := Classical.not_imp.1 h0
  obtain ⟨U, u1, u2⟩ := ClosedProfiniteNodalTheorem.exists_le_nml_of_isOpen (π := π) (N := N ⊓ N0) (hN.inter n1)
  obtain ⟨EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, c1⟩ := exists_profinite_quotient_level a1 a2 a3 u2.1
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p c1.2.2.2.1
  have hpro := ((ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p π.ker U u2.1).2 π1.ker q c1.2.2.2.2.2.2.2.2.2).1
  exact ⟨U, u1.trans inf_le_left, u2, EU, Γ1, E1, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    π1, Q, q, c1, LevelTreeComparison.MaximalProPQuotient.WE_of_proP_quotient p a2 u2.1 c1 hpro hW, fun z z1 _ z2 => n2 ⟨U, u1.trans inf_le_right, u2, π1.ker, _, _,
      inferInstance, inferInstance, inferInstance, inferInstance, q, z, c1.2.2.2.2.2.2.2.2.2, z1,
      (LevelTreeComparison.MaximalProPQuotient.finiteOrbit_iff_of_proP_quotient p ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds a2 u2.1 (fun e _ => NodalCurveGraphOfGroups.mem_normalizer_of_normal u2 e) c1 z).2 z2⟩⟩

theorem smoothXorGraphFromOpenChi_of_smoothXorCofinalNodes (hA : ProfiniteInertiaChiOnH2Iff p) (hN : SmoothXorCofinalNodes p) : SmoothXorGraphFromOpenChi p := by
  intro hp Γ E _ _ _ _ _ _ π g α β hb hW hO
  have ⟨a1, a2, a3, a4, a5⟩ := hb
  have no : ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π (nl π.ker) g True →
      ¬ ∃ (k : ℕ) (G : MarkedGraphOfGroups.CuspidalGraphOfGroups π.ker k 0), ClosedProfiniteNodalTheorem.LeglessNodalConclusion p π g G := fun h hG => by
    rcases ClosedProfiniteNodalTheorem.smoothCurveOrGraphOfGroups_holds p hp Γ E π g α β hb hW ((ProfiniteSurfaceLocalTheorem.converse_weight_condition p hp Γ E π g a1 a2 a3 a4 h).2.1 α β a5)
      with k1 | k1
    · exact k1.2 hG
    · exact k1.2 h
  obtain ⟨U, u1, u2⟩ := id hO
  rcases hN hp Γ E π g α β hb hW ((hA hp Γ E π g α β hb hW).2 ⟨U, u1, fun e h _ => u2 e h⟩) with k1 | k1
  · exact Or.inl ⟨k1.1, no k1.1⟩
  · obtain ⟨k, G, hG, -⟩ := ClosedProfiniteNodalTheorem.closedNodalTheoremCofinalNodes_holds p hp Γ E π g α β ⟨a1, a2, a3, rfl, by omega, a5, hO, hW⟩ k1.1
    exact Or.inr ⟨⟨k, G, hG⟩, k1.2⟩

theorem ex_h2e (hT : CompleteCurveLocalTheoremFromWeights p) : GlobalChiOnH2FromWeights p := by
  intro hp Γ E _ _ _ _ _ _ π g a b ⟨a1, a2, a3, a4, a5, a6⟩ h1 h2
  exact ((LocalTheoremFromWeights₂.localTheoremNonsplitExtension_holds₂ p hp Γ E π g a b a1 a2 a3 a4 a5).2
    ((hT hp Γ E π g a b a1 a2 a3 a4 a5).1 ⟨a6, h1, h2⟩)).1

end AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems

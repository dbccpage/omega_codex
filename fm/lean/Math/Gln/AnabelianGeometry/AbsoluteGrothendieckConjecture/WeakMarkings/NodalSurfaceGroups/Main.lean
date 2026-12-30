import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.CompleteCurves

namespace AbsoluteGrothendieck.WeakMarkings.NodalSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.CharacterOnH2FromWeights AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up largest_proL_quotient_holds Quo IsOpenNormalInExtension)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain (as_cpt)
open AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient (WE_of_proP_quotient)
open AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem (tp)
open AbsoluteGrothendieck.ClosedProfiniteNodalTheorem (IsClosedSurfaceGroupExtension₂)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem chi_on_h2_open_of_weights_of_cofinal_nodes (hH : NodeGivesChiOnH2 p) (hp : p ≠ 2) {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g : ℕ}
    {α β : Fin g → π.ker} (hB : IsClosedSurfaceGroupExtension₂ p π α β) (hW : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π) (h1 : W1E p π) (hc : ClosedGroupLevels.HoldsOnCofinalNormalSubgroups π) :
    ClosedGroupLevels.H2O p π α β := by
  obtain ⟨hΓ, hπ, hs, hg, hP⟩ := hB
  have := as_cpt p hπ
  obtain ⟨V, ψ, W, hV, hWo, h0, h2, h3⟩ := h1
  obtain ⟨N, hle, hN, hd⟩ := hc V hV
  obtain ⟨EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, hQ⟩ := exists_profinite_quotient_level hΓ hπ hs hN.1
  have hk : ∀ (e : E) (f : π.ker), MulAut.conjNormal e f ∈ N ↔ f ∈ N :=
    fun e f => ⟨fun h => by simpa using hN.2 e⁻¹ _ h, hN.2 e f⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := id hQ
  have := as_cpt p q4
  have hpro := ((largest_proL_quotient_holds p π.ker N hN.1).2 π1.ker q q10).1
  obtain ⟨⟨g1, α1, β1, hS⟩, hT⟩ := ClosedGroupLevels.proP_quotient_invariants_holds p π.ker g 0 α β _ N π1.ker q rfl (by omega) hP hN.1 q10
  have key : ∀ e : EU, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp α) (tp β) (MulAut.conjNormal (e : E)) (chE π e) ↔
      NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp α1) (tp β1) (MulAut.conjNormal (Q e)) (chE π1 (Q e)) := fun e => by
    rw [show chE π1 (Q e) = chE π (e : E) by simp only [chE, q8]]
    exact (hT g1 0 α1 β1 _ hS).2 (MulAut.conjNormal (e : E)) (MulAut.conjNormal (Q e)) _ (continuous_conjNormal_ker₂ π _)
      (continuous_conjNormal_ker₂ π1 _) (hk e) (PuncturedLineGroup.Cv.quotient_map_conjNormal hQ e)
  obtain ⟨z, z1, z2⟩ := ClosedGroupLevels.Lv.exists_node_of_hasFiniteProcyclicOrbit hN.1 hd q10
  obtain ⟨U, u1, u2⟩ := hH hp Γ1 E1 π1 g1 (tp α1) (tp β1) ⟨q3, q4, q5, hpro, hS.2, WE_of_proP_quotient p hπ hN.1 hQ hpro hW⟩
    (ex_down hπ hN hQ hle hWo h0 h2 h3)
    ⟨z, z1, (LevelTreeComparison.MaximalProPQuotient.finiteOrbit_iff_of_proP_quotient p ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds hπ hN.1 (fun e _ => NodalCurveGraphOfGroups.mem_normalizer_of_normal hN e) hQ z).1 z2⟩
  refine ⟨U ⊓ Γ1, u1.inter q3, fun e h4 => ?_⟩
  obtain ⟨e1, k1⟩ := q5 ⟨_, h4.2⟩
  obtain ⟨e', rfl⟩ := q7 e1
  have k2 : π e' = π e := Subtype.ext ((q8 e').symm.trans (congrArg Subtype.val k1))
  have k3 := (key e').2 (u2 _ (by rw [k1]; exact h4.1))
  rw [chE, k2] at k3
  exact ex_inner k2 k3

theorem profinite_nodal_theorem_of_chi_on_h2 (hH : NodeGivesChiOnH2 p) : NodalTheoremProfinite p := by
  intro hp Γ E _ _ _ _ _ _ π g α β hB hW h1 hc
  have ⟨a1, a2, a3, a4, a5⟩ := hB
  exact ClosedProfiniteNodalTheorem.closedNodalTheoremCofinalNodes_holds p hp Γ E π g α β ⟨a1, a2, a3, rfl, by omega, a5, chi_on_h2_open_of_weights_of_cofinal_nodes hH hp hB hW h1 hc, hW⟩ hc

theorem smoothXorGraphFromWeights_of_nodeGivesChiOnH2 (hH : NodeGivesChiOnH2 p) : SmoothXorGraphFromWeights p := by
  intro hp Γ E _ _ _ _ _ _ π g α β hB hW h1
  have ⟨a1, a2, a3, a4, a5⟩ := hB
  rcases smoothXorCofinalNodes_holds p hp Γ E π g α β hB hW h1 with k | k
  · exact smoothXorGraphFromOpenChi_holds p hp Γ E π g α β hB hW
      ⟨⊤, isOpen_univ, fun e _ => (ProfiniteSurfaceLocalTheorem.converse_weight_condition p hp Γ E π g a1 a2 a3 a4 k.1).2.1 α β a5 e⟩
  · exact smoothXorGraphFromOpenChi_holds p hp Γ E π g α β hB hW (chi_on_h2_open_of_weights_of_cofinal_nodes hH hp hB hW h1 k.1)

end
end AbsoluteGrothendieck.WeakMarkings.NodalSurfaceGroups

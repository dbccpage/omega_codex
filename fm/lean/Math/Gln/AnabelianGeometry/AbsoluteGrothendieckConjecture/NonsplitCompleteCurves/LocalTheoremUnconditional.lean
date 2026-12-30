import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.SmoothCurveNoNode

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
variable (p : ℕ) [Fact p.Prime]

def LocalCriterionProPExtension : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    ProP p π.ker → SurfSys p ⊤ g a b →
    ((H2E p π a b ∧ HasHodgeTateSectionG1 p π ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (Fin.elim0 : Fin 0 → π.ker)) ↔
      CrossedProductExtension.IsCurveE p π.ker.subtype π (Fin.elim0 : Fin 0 → π.ker) g)

theorem nonsplit_descent_holds : Dsc_Cut p := CompleteCurveDescent₂.completeCurve_descent_from_open_subgroup p (CurveGroupIsomorphisms.curve_group_isom_descent p)
theorem localTheoremProPExtension_holds : LocalTheoremProPExtension p := TopE0_of p (CurveGroupIsomorphisms.curve_group_isom_descent p)
theorem localTheoremProPExtensionAnyWeights_holds : LocalTheoremProPExtensionAnyWeights p := top_G0 p (localTheoremProPExtension_holds p) (nonsplitWeightCondition_holds p)
theorem localConverseProPExtension_holds : LocalConverseProPExtension p := nonsplit_converse_implication_holds p (NodalSurfaceGroup.smoothCurveGroupNoNode_holds₂ p)
theorem localCriterionProPExtension_holds : LocalCriterionProPExtension p := by
  intro hp Γ E _ _ _ _ _ _ π g a b a1 a2 a3 a4 a5
  refine ⟨fun h => localTheoremProPExtensionAnyWeights_holds p hp Γ E π g a b a1 a2 a3 a4 a5 h.1 h.2.1 h.2.2, fun h => ?_⟩
  obtain ⟨h1, -, h2, h3⟩ := localConverseProPExtension_holds p hp Γ E π g a b a1 a2 a3 a4 a5 h
  exact ⟨h1, h2, h3⟩

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct

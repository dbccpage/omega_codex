import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.HodgeTateJetsStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Curves.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Curves.QuotientField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Theorems

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
noncomputable section
section
variable {p : ℕ} [Fact p.Prime]

theorem cofinalJets_iff_cofinal_weightCondition (hW : WeightConditionFromJets p) (hp : p ≠ 2) {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n : ℕ}
    {α β : Fin g → π.ker} {x : Fin n → π.ker} (a1 : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (a2 : Continuous π)
    (a3 : Function.Surjective π) (a4 : 1 ≤ n) (a5 : 3 ≤ 2 * g + n) (a6 : PreAll α β x) (a7 : MkAll p π x) :
    CofinalHodgeTateJetHypotheses p π x ↔ ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, IsOpenNormalInExtension p π U ∧ HypW p π x U :=
  forall₂_congr fun _ _ => exists_congr fun U => and_congr_right fun _ => and_congr_right fun h =>
    hW hp Γ E π g n α β x U a1 a2 a3 a4 a5 a6 a7 h

theorem localTheoremJets_of_weightConditionFromJets (hW : WeightConditionFromJets p) : LocalTheoremJets p := fun hp Γ E _ _ _ _ _ _ π g n α β x a1 a2 a3 a4 a5 a6 a7 h =>
  localTheoremAlgebraicForm_holds p hp Γ E π g n α β x a1 a2 a3 a4 a5 a6 a7 ((cofinalJets_iff_cofinal_weightCondition hW hp a1 a2 a3 a4 a5 a6 a7).1 h)

theorem localTheoremJetsEquivalence_of_weightCondition (hW : WeightConditionFromJets p) : LocalTheoremJetsEquivalence p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x a1 a2 a3 a4 a5 a6 a7
  refine (cofinalJets_iff_cofinal_weightCondition hW hp a1 a2 a3 a4 a5 a6 a7).trans
    ⟨isGaloisGroupUnramifiedOutside_holds p hp Γ E π g n α β x a1 a2 a3 a4 a5 a6 a7, fun h => ?_⟩
  obtain ⟨KK, _, _, ac, a⟩ := PuncturedLineGroup.Cv.curveQuotientField_QA_holds p Γ E π g n x True a2 h
  exact (PuncturedLineGroup.Cv.localTheoremConverse_of_prime p hp Γ E π g n α β x KK ac a1 a2 a3 a4 a5 a6 a7 a).2

theorem localStepJets_of_weightConditionFromJets (hW : WeightConditionFromJets p) : LocalStepJets p := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x _ v hc hs hP hM
  refine and_congr_right fun hp => and_congr_right fun _ => and_congr_right fun _ => exists_congr fun ι =>
    exists_congr fun x' => and_congr_right fun hι => and_congr_right fun hx => and_congr_left fun _ => ?_
  obtain ⟨g1, g2, g3, g4, g5⟩ := ProLQuotientsDensityOne.proLQuotientsDensityOne_Gm p k E pr m x ι x' hc hs hP hM hι hx
  have : CompactSpace (LocalLinesDensityOne.Gam pr p ι) := isCompact_iff_compactSpace.1 g1.isCompact
  exact cofinalJets_iff_cofinal_weightCondition hW hp isOpen_univ g2 g3 (by omega) (by omega) g4 g5
end

theorem globalTheoremJets_of_localStepJets (hL : ∀ (p : ℕ) [Fact p.Prime], LocalStepJets p) : GlobalTheoremJets := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x e P d he hB hε hc hs hP hM hd hV hden hloc
  refine ProLQuotientsDensityOne.densityOneProLTheorem_holds k E pr ε m x e P d he hB hε hc hs hP hM hd hV hden fun v hv => ?_
  obtain ⟨p, _, _, h⟩ := hloc v hv
  exact ⟨p, inferInstance, inferInstance, (hL p k E pr ε m x v hc hs hP hM).1 h⟩

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms

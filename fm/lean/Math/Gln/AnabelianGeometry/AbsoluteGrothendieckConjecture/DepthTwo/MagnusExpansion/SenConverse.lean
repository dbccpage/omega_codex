import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SenConverseStatement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

theorem senConverse_of_twist_of_kernel (p : ℕ) [Fact p.Prime] (hH1 : derivOfCyclotomicTwist p) (hH2 : senKernelLemma p)
    (hH3 : senConverseOfKernelInvariants p) : senConverseIntWeights p := by
  intro I _ _ Hr H1 U Θ hp hH1o hle hU hΘ hss
  refine hH3 I Hr H1 U Θ hp hH1o hle hU hΘ hss fun k => ?_
  obtain ⟨hUk, hΘk⟩ := hH1 I Hr H1 U Θ k hH1o hle hU hΘ
  exact hH2 I Hr H1 _ _ hp hH1o hle hUk hΘk

theorem senKernelLemma_of_parts (p : ℕ) [Fact p.Prime] (ha : existsFramesAtEveryLevel p) (hb : derivCommutesWithAction p)
    (hc : logStableImpPowStable p) (hd : stableSubspaceSpannedByFixed p) (he : senKernelLemmaOfFrame p) :
    senKernelLemma p := by
  intro I _ _ Hr H1 U Θ hp hH1o hle hU hΘ
  rcases isEmpty_or_nonempty I with hI | hI
  · refine ⟨H1, hH1o, le_rfl, fun v _ => ⟨0, Fin.elim0, Fin.elim0, fun l => Fin.elim0 l, ?_⟩⟩
    funext i
    exact isEmptyElim i
  · have hU1 : isContinuousPadicRep p H1 U :=
      ⟨fun σ hσ τ hτ => hU.1 σ (hle hσ) τ (hle hτ),
        fun k => (hU.2 k).mono fun σ h hσ => h (hle hσ)⟩
    obtain ⟨H', c, hH'o, hH'1, hF⟩ := ha I H1 U hp hH1o hU1
    exact he hb hc hd I Hr H1 H' U Θ (0 + c) hp hH1o hle hU hΘ hH'o hH'1 (hF 0)

theorem H_of_pieces (p : ℕ) [Fact p.Prime] (hH1 : derivOfCyclotomicTwist p) (ha : existsFramesAtEveryLevel p)
    (hb : derivCommutesWithAction p) (hc : logStableImpPowStable p) (hd : stableSubspaceSpannedByFixed p)
    (he : senKernelLemmaOfFrame p) (hH3 : senConverseOfKernelInvariants p) : senConverseIntWeights p :=
  senConverse_of_twist_of_kernel p hH1 (senKernelLemma_of_parts p ha hb hc hd he) hH3

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top

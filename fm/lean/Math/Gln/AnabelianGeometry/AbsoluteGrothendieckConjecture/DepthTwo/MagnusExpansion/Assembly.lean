import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo

theorem depthTwo_of_magnus_of_senConverse (p : ℕ) [Fact p.Prime] (hC : foxDerivProjectionVanishing p) (h1 : existsMagnusSeries p)
    (h2 : cubeVanishingIsCoordCombination p) (h3 : coordCombinationVanishesOnCube p) (h4 : magnusActionIsRep p) (hG : derivLengthTwoDiagonalisable p)
    (hH : senConverseIntWeights p) (h5 : eigenCovectorTransfer p) : depthTwoFromWeightsOneCusp p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e hp hyp
  obtain ⟨μ, hμ⟩ := h1 H0 V g gen ρ e hp hyp
  obtain ⟨A, hA⟩ := h4 H0 V g gen ρ e hp hyp μ hμ 2
  obtain ⟨H1, hH1o, hH1, Θ, hΘ, hss⟩ := hG hC H0 V g gen ρ e hp hyp μ hμ A hA
  obtain ⟨H', hH'o, hH'1, m, c, k, hc, hspan⟩ :=
    hH (nonemptyWordLe (g * 2) 2) H0 H1 A Θ hp hH1o hH1 hA.2.2 hΘ hss
  obtain ⟨heig, hsp⟩ := h5 H0 V (g * 2) ρ μ A hA.1 H' m c k hc hspan
  refine ⟨H', hH'o, le_trans hH'1 hH1, fun f hf => ?_⟩
  obtain ⟨d, rfl⟩ := h2 H0 V g gen ρ e hp hyp μ hμ f hf
  obtain ⟨t, ht⟩ := hsp d
  exact ⟨m, t, fun l => magnusCoordCombination p μ (c l), k, fun l => ⟨h3 V g gen μ hμ (c l), heig l⟩, ht⟩

theorem deriv_lengthTwo_diagonalisable_of_blocks (p : ℕ) [Fact p.Prime] (hG1 : continuousRepHasDerivative p) (hG2 : derivLengthTwoTensorSum p)
    (hG3 : linearBlockDiagonalisableZeroOne p) (hA0 : existsFoxDataFreeBasis p) (hG4 : projContractionProjEqZero p) (hG5 : derivDegreeRaisingSymmPart p)
    (hG6 : derivKernelBlockEqZero p) (hG7 : WordBlockMatrixDiagonalisable p) : derivLengthTwoDiagonalisable p := by
  intro hC H0 V _ _ _ _ _ _ g gen ρ e hp hyp μ hμ A hA
  obtain ⟨Θ, hΘ⟩ := hG1 (nonemptyWordLe (g * 2) 2) H0 A hp hyp.1 hA.2.2
  have hg : magnusDerivHypotheses p H0 V g gen ρ e μ A Θ := ⟨hp, hyp, hμ, hA, hΘ⟩
  refine ⟨H0, hyp.1, le_rfl, Θ, hΘ, ?_⟩
  obtain ⟨h2a, h2b⟩ := hG2 H0 V g gen ρ e μ A Θ hg
  exact hG7 (g * 2) Θ h2a h2b (hG3 H0 V g gen ρ e μ A Θ hg) (hG4 hC hA0 H0 V g gen ρ e μ A Θ hg)
    (hG5 H0 V g gen ρ e μ A Θ hg)
    (hG6 H0 V g gen ρ e μ A Θ hg (hG5 H0 V g gen ρ e μ A Θ hg) (hG4 hC hA0 H0 V g gen ρ e μ A Θ hg))

theorem Top_of_pieces (p : ℕ) [Fact p.Prime] (hC : foxDerivProjectionVanishing p) (h1 : existsMagnusSeries p)
    (h2 : cubeVanishingIsCoordCombination p) (h3 : coordCombinationVanishesOnCube p) (h4 : magnusActionIsRep p) (hG1 : continuousRepHasDerivative p)
    (hG2 : derivLengthTwoTensorSum p) (hG3 : linearBlockDiagonalisableZeroOne p) (hA0 : existsFoxDataFreeBasis p) (hG4 : projContractionProjEqZero p)
    (hG5 : derivDegreeRaisingSymmPart p) (hG6 : derivKernelBlockEqZero p) (hG7 : WordBlockMatrixDiagonalisable p) (hH : senConverseIntWeights p) (h5 : eigenCovectorTransfer p) :
    depthTwoFromWeightsOneCusp p :=
  depthTwo_of_magnus_of_senConverse p hC h1 h2 h3 h4 (deriv_lengthTwo_diagonalisable_of_blocks p hG1 hG2 hG3 hA0 hG4 hG5 hG6 hG7) hH h5

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top

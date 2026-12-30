import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeThreeStatement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo

theorem kernelBlock_eq_zero_of_degreeThree (p : ℕ) [Fact p.Prime] (h4 : magnusActionIsRep p) (h1 : continuousRepHasDerivative p)
    (ha : relatorDegreeTwoThreeEquations p) (hb : kernelBlockZeroOfEquations p) : derivKernelBlockEqZero p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e μ A Θ hg _ hG4 y y' u hy hy' hu
  obtain ⟨ω, c, hω, hE⟩ := ha h4 h1 H0 V g gen ρ e μ A Θ hg
  exact hb (g * 2) Θ hG4 ω c hω hE y y' u hy hy' hu

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top

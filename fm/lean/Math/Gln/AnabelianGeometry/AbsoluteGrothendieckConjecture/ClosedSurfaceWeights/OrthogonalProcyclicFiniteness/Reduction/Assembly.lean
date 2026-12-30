import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
variable (p : ℕ) [Fact p.Prime]

theorem orthogonalProcyclicFiniteness_of_steps (hcoc : crossedMapsSpanModCoboundaries p) (hfix : cocyclePartsCoboundaryOnProcyclic p) (hspl : existsEquivariantProduct p)
    (hquad : productQuadraticDefect p) (hroot : edgeQuadraticHasDistinctRoots p) (htree : charactersFormReducedTree p) (hcnt : reducedTreeEdgeOrbitBound p) :
    OrthogonalProcyclicFiniteness p := by
  intro F _ _ _ _ _ _ g a b k c hP hS hM hN hO
  have H : orthogonalProcyclicHypotheses p g a b c := ⟨hP, hS, hM, hN, hO⟩
  obtain ⟨d, hd⟩ := hcoc F g a b k c H
  obtain ⟨μ, hμ⟩ := hfix F g a b k c H d hd
  obtain ⟨mul, ν, hs⟩ := hspl F g a b k c H d μ hd hμ
  obtain ⟨κ, hq⟩ := hquad F g a b k c H d μ mul ν hd hμ hs
  obtain ⟨y, y', hr⟩ := hroot F g a b k c H d μ mul ν κ hd hμ hs hq
  obtain ⟨V, _, _, _, _, _, _, o, t, ht, hred⟩ := htree F g a b k c H d μ mul ν κ y y' hd hμ hs hq hr
  exact hcnt F g a b k c H V o t ht hred

end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂

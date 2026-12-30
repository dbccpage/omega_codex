import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs

namespace ProPGrothendieck.MarkedSurfaceGroups
theorem markedSurfaceClaim_of_markedNormalForm (nd : ProPGrothendieck.MarkedSurfaceGroups.MarkedNormalForm) (hy : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.MotionAndWeightsConsequence) : ProPGrothendieck.MarkedSurfaceGroups.MotionGivesWeightsNoFiniteOrbit := by
  intro p _ K _ _ _ hp Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g n a b x j π u h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 s
  obtain ⟨_, M, Z, W, E', _, _, _, _, _, j', κ, m, ov, w, f, s', -⟩ := nd p K hp Ω Q E F A R g n a b x j π u h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact (hy p M Z E' j' κ m ov W (s'.1 s)).imp w.2 f.2
end ProPGrothendieck.MarkedSurfaceGroups

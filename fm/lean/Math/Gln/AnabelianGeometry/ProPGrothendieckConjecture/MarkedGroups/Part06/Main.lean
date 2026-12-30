import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs

namespace ProPGrothendieck.MarkedSurfaceGroups
theorem curveOfWeightsNoFiniteOrbit_of_markedNormalForm (nd : MarkedNormalForm) (ky : ExistsCurveFibreOfWeights) (gy : GeometricOfCurveFibre) : CurveOfWeightsNoFiniteOrbit := by
  intro p _ K _ _ _ hp Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g n a b x j π u h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hw hf
  obtain ⟨_, M, Z, W, E', _, _, _, _, _, j', κ, m, ov, w, f, -, c⟩ := nd p K hp Ω Q E F A R g n a b x j π u h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨y, hy⟩ := ky p M Z E' j' κ m ov W (w.1 hw) (f.1 hf)
  exact c.2 (gy p M Z E' j' κ m ov W y hy)
end ProPGrothendieck.MarkedSurfaceGroups

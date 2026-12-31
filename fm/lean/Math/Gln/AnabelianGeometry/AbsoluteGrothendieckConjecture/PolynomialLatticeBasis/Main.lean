import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlgebraLatticeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PolynomialLatticeBasis.GaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PolynomialLatticeBasis.BasisDescent

open Polynomial Matrix

namespace AbsoluteGrothendieck

theorem polynomialLatticeBasis_holds : AbsoluteGrothendieck.polynomialMatrixLatticeLemma := by
  intro F _ _ _ m g hg
  obtain ⟨e₀, he₀, h1₀, h2₀⟩ := exists_polynomial_basis_gaussNorm_det_eq_one g hg
  obtain ⟨e, he, h1, h2, h0⟩ := exists_basis_gaussReducedDegree_det_eq_zero g _ e₀ rfl he₀ h1₀ h2₀
  obtain ⟨c, hc, h, hh, hdet⟩ := gaussReducedDegree_zero e.det he h0
  exact ⟨e, h1, h2, c, hc, h, hh, hdet⟩

end AbsoluteGrothendieck

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.GramMatrix.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.GramMatrix.Pairing

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem first_gram_matrix : FirstGramMatrixNonorthogonalForms p := by
  intro H0 F _ _ _ _ _ _ ρ V W N L A r _ _ hNW hN hS
  exact ⟨gr_gram L A N r hN hS, gr_pair L A N r hNW hS⟩

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

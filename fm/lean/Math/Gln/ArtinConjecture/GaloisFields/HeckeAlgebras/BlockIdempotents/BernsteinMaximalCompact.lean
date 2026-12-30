import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BlockIdempotents.UnramifiedCriterion
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam

theorem h0_bernstein_maximalCompact_holds : ArtinGalois.Fam.BernsteinOfUnramifiedHeckeAction := by
  unfold ArtinGalois.Fam.BernsteinOfUnramifiedHeckeAction
  intro h1 h2 h3 h4
  exact ArtinGaloisProofs.BernsteinMaximalCompactElement.X_of h1 h2 h3 h4

end ArtinGalois.Fam

import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Corollary
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalPath.Concatenation
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Corollary.GoodPoints
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Corollary.Control
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Part03
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.ProductFamily
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem cor : ST.cor (p := p) :=
  ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath.PathConcatenation.cor_of cor_good cor_control lemma5b prodFam

end ArtinAllFieldsProofs.CrystallinePath

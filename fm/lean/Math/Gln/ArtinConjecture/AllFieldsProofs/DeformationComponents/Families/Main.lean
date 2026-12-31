import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalPath.Concatenation
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryField.Field
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryField.Root
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryField.Splitting
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryField.Degree
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryField.Dilation
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryField.Image
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.ProductFamily
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Part01
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Part02
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.CrystallineLift.Main
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Part02
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem three : ST.three (p := p) :=
  ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath.PathConcatenation.three_of (lemma7_of l7_field l7_root l7_split l7_d l7_dil l7_image prodFam lemma4 lemma5a) lemma8 three_b

end ArtinAllFieldsProofs.CrystallinePath

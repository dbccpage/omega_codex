import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.SplittingAlgebra.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l7_split : ST.splittingComponentThroughPoint (p := p) := fun C E E₀ X Y I _ P g θ hP hθ y' r hr hr0 =>
  L7Split.main X Y P g θ hP hθ y' r hr hr0

end ArtinAllFieldsProofs.CrystallinePath

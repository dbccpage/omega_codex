import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ConjugationFamily.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem componentExistence_small : ST.componentStableSmallConj (p := p) := fun _C _w _𝒦 _ _ X ρ h _ _ _ hγ e hV =>
  ArtinAllFieldsProofs.CrystallineConjugationSeries.small X ρ h hγ e hV

end ArtinAllFieldsProofs.CrystallinePath

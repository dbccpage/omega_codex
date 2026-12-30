import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.ComparisonAndCount
set_option autoImplicit false
open ArtinGalois.Fam
namespace ArtinGaloisProofs.CochainHomotopyLifting
def Inputs : Prop :=
  OpsIn2 ∧ (∀ B : Base, DescendedLatticeFreeSpanning (B := B)) ∧ IwasawaCompleteForOpenIdeals ∧ OpenFin ∧ GalStabIn ∧ UOperatorUniformizerChange ∧ RnComm ∧ RkBd
end ArtinGaloisProofs.CochainHomotopyLifting

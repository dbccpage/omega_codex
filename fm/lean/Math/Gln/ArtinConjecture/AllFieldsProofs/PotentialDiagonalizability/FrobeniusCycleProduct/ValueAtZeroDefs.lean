import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.Defs
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.Left
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

abbrev tensorAinfValueAtZero (E : PadicCoeffField p) : IntegersTensorAinf E →ₐ[ℤ_[p]] IntegersTensorAinf E :=
  Algebra.TensorProduct.map (AlgHom.id ℤ_[p] (OE E)) (piA p)
end ThetaMeasures.Left

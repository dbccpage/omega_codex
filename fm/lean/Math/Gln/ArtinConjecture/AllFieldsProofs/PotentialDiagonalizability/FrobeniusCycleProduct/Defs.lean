import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.CyclotomicPower
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.Left
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]
abbrev phiPi (E : PadicCoeffField p) : IntegersTensorAinf E →ₐ[ℤ_[p]] IntegersTensorAinf E :=
  Algebra.TensorProduct.map (AlgHom.id ℤ_[p] (OE E)) ((φA (p := p)).comp (piA p))
abbrev tensorAinfFrobenius (E : PadicCoeffField p) : IntegersTensorAinf E →+* IntegersTensorAinf E :=
  (Algebra.TensorProduct.map (AlgHom.id ℤ_[p] (OE E)) (φA (p := p))).toRingHom

def cyc {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (φ : R →+* R) : ℕ → Matrix (Fin n) (Fin n) R
  | 0 => 1
  | k + 1 => M * (cyc M φ k).map φ

end ThetaMeasures.Left

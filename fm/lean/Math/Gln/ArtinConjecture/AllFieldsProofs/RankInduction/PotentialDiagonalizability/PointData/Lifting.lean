import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.SpecialFibreLift.Main
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem liftPt (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (z : (X.sf n st).Tp X.S) (hz : (X.sf n st).Sol z) :
    ∃ h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E), X.ExactPositionPoint st h ∧ X.red st h = z :=
  ArtinAllFieldsProofs.EmbeddingComponentsPointLift.liftPt_of B hE.split X hX st z hz X.liftS X.unitS
end ArtinAllFieldsProofs.PotentialDiagonalisability

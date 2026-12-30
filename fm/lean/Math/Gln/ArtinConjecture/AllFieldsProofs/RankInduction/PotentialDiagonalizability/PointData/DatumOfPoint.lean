import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.PointDatum.Main
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem ptDat (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) :
    ∃ (δ : Dat (liftLam (lamOfK n st)) (inc (le_refl E))) (H : Subgroup (Γ p)),
      IsDatOf ((X.mat st h).map (toR (inc (le_refl E)))) δ ∧ Rational B.𝒦 B.M ϖ δ H :=
  ArtinAllFieldsProofs.PointDatumIntegralLift.ptDat_main B ϖ hE X hX st h hP
end ArtinAllFieldsProofs.PotentialDiagonalisability

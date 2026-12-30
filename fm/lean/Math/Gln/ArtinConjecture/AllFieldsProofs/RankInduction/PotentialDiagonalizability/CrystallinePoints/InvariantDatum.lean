import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.ElementaryDivisors.Main
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem l8core (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (𝒜 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p (OE E)))
    (δ : Dat (liftLam (lamOfK n st)) (inc (le_refl E))) (ρV : Γ p → GL (Fin n) (OE E)) (hD : IsDatOf 𝒜 δ)
    (hinv : ∀ g ∈ B.𝒦.fixingSubgroup, (ρV g).val.map ((rB p _).comp (aR p _)) * δ.P.map (mσ _ g).B = δ.P)
    (hA0 : ∀ g ∈ B.𝒦.fixingSubgroup, δ.A0.val.map (mσ _ g).B = δ.A0.val) :
    ∃ δ' : Dat (liftLam (lamOfK n st)) (inc (le_refl E)), δ'.P = δ.P ∧ δ'.A0 = δ.A0 ∧ IsDatOf 𝒜 δ' ∧
      ∀ g ∈ B.𝒦.fixingSubgroup, δ'.γ.val.map (gD _ g) = δ'.γ.val :=
  ArtinAllFieldsProofs.GaloisActionBdRComponents.l8core' B ϖ hE st 𝒜 δ ρV hD hinv
end ArtinAllFieldsProofs.PotentialDiagonalisability

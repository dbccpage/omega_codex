import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.NearbyData.Main
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem l6Near {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {A : Type} [CommRing A]
    [Algebra ℤ_[p] A] (hA : Coef p A) {o : OE E →ₐ[ℤ_[p]] A} (δ : Dat lam o) :
    ∃ h : ℕ, ∀ s : ℕ, ∃ κ m : ℕ, ∀ γ' : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A),
      (∀ i j, IsSmallInDeRham p A κ m ((γ' - δ.γ.val) i j)) → ∃ (δ' : Dat lam o) (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)),
        δ'.A0 = δ.A0 ∧ δ'.γ.val = γ' ∧ (∀ i j, IsPowMultipleOfAmax p A s (X i j)) ∧
        (tB p A ^ h • (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) + X) * δ'.P = tB p A ^ h • δ.P :=
  ArtinAllFieldsProofs.NearbyUnitMatrix.l6NearAux hA δ
end ArtinAllFieldsProofs.PotentialDiagonalisability

import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FiniteCoefficientField.Main
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem entriesFin (𝒦 : PadicCoeffField p) [FiniteDimensional ℚ_[p] 𝒦] (V : LRep p n) (hc : ResLiftQ 𝒦 V)
    (hmul : ∀ a ∈ 𝒦.fixingSubgroup, ∀ b ∈ 𝒦.fixingSubgroup, V (a * b) = V a * V b) :
    ∃ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ ∧
      ∀ g ∈ 𝒦.fixingSubgroup, ∀ i j, (V g : Matrix (Fin n) (Fin n) (Qp p)) i j ∈ E₀ :=
  ArtinAllFieldsProofs.GaloisEntriesFiniteExtension.entriesFin' 𝒦 V hc.1 hmul
end ArtinAllFieldsProofs.PotentialDiagonalisability

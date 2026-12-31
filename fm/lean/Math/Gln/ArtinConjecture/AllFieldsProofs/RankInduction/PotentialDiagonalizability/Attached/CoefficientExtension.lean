import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.Functoriality
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DatumSpecialisation.CoefficientExtension
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem attached_of_coeff_extension (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) {E' E'' : PadicCoeffField p}
    [FiniteDimensional ℚ_[p] E'] [FiniteDimensional ℚ_[p] E''] (h : E ≤ E') (h' : E' ≤ E'')
    (lam : SgK B.𝒦 E → Fin n → ℕ) (δ : Dat (liftLam lam) (inc h)) (δ' : Dat (liftLam lam) (inc (h.trans h')))
    (ho : Over (inc h') δ δ') (ρ : LRep p n) : IsAttachedWithin B.𝒦 B.M ϖ δ ρ → IsAttachedWithin B.𝒦 B.M ϖ δ' ρ := by
  intro ha κ m
  obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1, o1, r1⟩ := ha κ m
  obtain ⟨d, b⟩ := ArtinAllFieldsProofs.DatumSpecialisation.mapDat h h' δ₁
  refine ⟨d, H₁, fun g => Matrix.GeneralLinearGroup.map (inc h').toRingHom (ρ₁ g), Over.eq b ho a1,
    Over.near b ho n1, ((ratMap B ϖ δ₁).2.2 (inc h') d rfl b).2 H₁ ρ₁ g1, o1, ?_⟩
  rw [toAlgClosure_inclusion]
  exact r1
end ArtinAllFieldsProofs.PotentialDiagonalisability

import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.FibresRelated
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.SamePeriodMatrixLine
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Attached.CoefficientExtension
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem sameP (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] (h : E ≤ E') (lam : SgK B.𝒦 E → Fin n → ℕ)
    (δ δ' : Dat (liftLam lam) (inc h)) (H H' : Subgroup (Γ p)) (hR : Rational B.𝒦 B.M ϖ δ H)
    (hR' : Rational B.𝒦 B.M ϖ δ' H') (hP : δ'.P = δ.P) (ρ ρ' : LRep p n) :
    IsAttachedWithin B.𝒦 B.M ϖ δ ρ → IsAttachedWithin B.𝒦 B.M ϖ δ' ρ' → ConnectsWithin B.M ρ ρ' := by
  intro a1 a2
  obtain ⟨A, _, _, S, δs, hRs, ⟨δ₀, h₀, o₀, e₀⟩, ⟨δ₁, h₁, o₁, e₁⟩⟩ := samePLine B ϖ hE h lam δ δ' H H' hR hR' hP
  have := S.fin S.x0
  have := S.fin S.x1
  exact connectsWithin_of_fibres B ϖ hE lam S δs (H ⊓ H') hRs S.x0 S.x1 δ₀ δ₁ o₀ o₁ ρ ρ'
    (attached_of_coeff_extension B ϖ hE h h₀ lam δ δ₀ e₀ ρ a1) (attached_of_coeff_extension B ϖ hE h h₁ lam δ' δ₁ e₁ ρ' a2)
end ArtinAllFieldsProofs.PotentialDiagonalisability

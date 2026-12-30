import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.UnramifiedFields
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.PointData.StepBaseChange
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem diagEndUnrBC (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) (m : ℕ) (hm : 0 < m) :
    ∃ (B₁ : Base p) (E₁ : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E₁) (hEE : E ≤ E₁) (ϖ₁ : OE E₁)
      (hE₁ : IsSplittingCoefficientField B₁ E₁ ϖ₁) (X₁ : DistinguishedElementData B₁.𝒦 E₁) (hK : B.𝒦 ≤ B₁.𝒦) (d : ℕ)
      (b : SgK B.𝒦 E × Fin d ≃ SgK B₁.𝒦 E₁),
      SplittingBaseChangeData X X₁ hEE hK b ∧ B₁.π = B.π ∧ B₁.x = B.x ∧ 2 ≤ d ∧
      ordCompl[p] m ∣ p ^ ArtinAllFields.EF.EveryFieldAutomorphy.resDeg B₁.𝒦 - 1 ∧ (∀ ψ₁ : SpecialFibreComponents E₁, frobeniusInvComponent ψ₁ ≠ ψ₁) ∧
      ∀ τ (c c' : Fin d), c ≠ c' → X₁.j (b (τ, c)) ≠ X₁.j (b (τ, c')) := by
  obtain ⟨B₁, E₁, hF, hEE, ϖ₁, hE₁, hK, d, b, hM, hπ, hx, hd, hμ, hf, hemb, hsep⟩ := diagEndUnrFields B ϖ hE m hm
  have := hF
  obtain ⟨X₁, hS, hj⟩ := stepKSub ϖ hE ϖ₁ hE₁ X hX hEE hK hM 1 one_pos (by rw [pow_one, hx]) b hemb
  refine ⟨B₁, E₁, hF, hEE, ϖ₁, hE₁, X₁, hK, d, b, hS, hπ, hx, hd, hμ, hf, ?_⟩
  intro τ c c' hcc' hjj
  obtain ⟨ζ, hζ, hne⟩ := hsep τ c c' hcc'
  exact hne ((hj _ _).1 hjj ζ hζ)
end ArtinAllFieldsProofs.PotentialDiagonalisability

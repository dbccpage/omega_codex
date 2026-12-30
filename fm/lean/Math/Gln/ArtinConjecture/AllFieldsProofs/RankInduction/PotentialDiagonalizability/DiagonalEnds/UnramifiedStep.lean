import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.UnramifiedBaseChange
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.UnramifiedPullback
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem diagEndUnr (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (m : ℕ) (hm : 0 < m) :
    ∃ (B₁ : Base p) (E₁ : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E₁) (hEE : E ≤ E₁) (ϖ₁ : OE E₁)
      (hE₁ : IsSplittingCoefficientField B₁ E₁ ϖ₁) (X₁ : DistinguishedElementData B₁.𝒦 E₁) (hK : B.𝒦 ≤ B₁.𝒦) (d : ℕ)
      (b : SgK B.𝒦 E × Fin d ≃ SgK B₁.𝒦 E₁),
      SplittingBaseChangeData X X₁ hEE hK b ∧ B₁.π = B.π ∧ B₁.x = B.x ∧ 2 ≤ d ∧
      ordCompl[p] m ∣ p ^ ArtinAllFields.EF.EveryFieldAutomorphy.resDeg B₁.𝒦 - 1 ∧
      (∀ ψ₁ : SpecialFibreComponents E₁, frobeniusInvComponent ψ₁ ≠ ψ₁) ∧
      ((∀ ψ : SpecialFibreComponents E, StrictAnti fun l : Fin n =>
          ∑ τ ∈ Finset.univ.filter (fun τ => X.j τ = ψ), lamOfK n st τ l) →
        ∀ ψ₁ : SpecialFibreComponents E₁, StrictAnti fun l : Fin n =>
          ∑ τ ∈ Finset.univ.filter (fun τ => X₁.j τ = ψ₁), lamOfK n (stSub b st) τ l) ∧
      ((∀ ψ : SpecialFibreComponents E, frobeniusInvComponent ψ ≠ ψ) → ∀ (k : ℕ) (w w' : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)),
        Relation.ReflTransGen (PhiModuleTheory.P.Step p frobeniusInvComponent ((k : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) fun _ _ => 1))
          ((k : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) w) ((k : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) w') →
        Relation.ReflTransGen
          (PhiModuleTheory.P.Step p frobeniusInvComponent ((k : ℤ) • PhiModuleTheory.P.A1.cs (X₁.sf n (stSub b st)) (activeSteps X₁ (stSub b st)) fun _ _ => 1))
          ((k : ℤ) • PhiModuleTheory.P.A1.cs (X₁.sf n (stSub b st)) (activeSteps X₁ (stSub b st)) (wSub hEE w))
          ((k : ℤ) • PhiModuleTheory.P.A1.cs (X₁.sf n (stSub b st)) (activeSteps X₁ (stSub b st)) (wSub hEE w'))) := by
  obtain ⟨B₁, E₁, hF, hEE, ϖ₁, hE₁, X₁, hK, d, b, hS, hπ, hx, hd, hμ, hf, hdiff⟩ := diagEndUnrBC B ϖ hE X hX m hm
  obtain ⟨h1, h2⟩ := diagEndUnrPull (n := n) X X₁ hEE hK b hS hx hd hdiff st
  exact ⟨B₁, E₁, hF, hEE, ϖ₁, hE₁, X₁, hK, d, b, hS, hπ, hx, hd, hμ, hf, h1, h2⟩
end ArtinAllFieldsProofs.PotentialDiagonalisability

import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SubdivisionDefs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DiagonalEndLift.Main
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem diagEndLift {B B₁ : Base p} {E E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E₁]
    (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (ϖ₁ : OE E₁) (hE₁ : IsSplittingCoefficientField B₁ E₁ ϖ₁) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x)
    (X₁ : DistinguishedElementData B₁.𝒦 E₁) (hEE : E ≤ E₁) (hK : B.𝒦 ≤ B₁.𝒦) {d : ℕ} (b : SgK B.𝒦 E × Fin d ≃ SgK B₁.𝒦 E₁)
    (hS : SplittingBaseChangeData X X₁ hEE hK b) (e : ℕ) (he : 0 < e) (hx : B₁.x ^ e = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ)
    (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (w : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) (ρ : LRep p n)
    (hP : X.ExactPositionPoint st h) (hd : (X.sf n st).IsDiagonalChain w (X.red st h)) (hA : IsAttachedToBreuilKisinPoint B.M ϖ X st h ρ) :
    ∃ t : Fin (N * d + 1) → GL (Fin n) (IntegersTensorAinf E₁), X₁.ExactPositionPoint (stSub b st) t ∧
      (X₁.sf n (stSub b st)).IsDiagonalChain (wSub hEE w) (X₁.red (stSub b st) t) ∧
      (X.IsUnbrokenTuple st (X.red st h) → X₁.IsUnbrokenTuple (stSub b st) (X₁.red (stSub b st) t)) ∧
      IsAttachedToBreuilKisinPoint B₁.M ϖ₁ X₁ (stSub b st) t ρ := by
  obtain ⟨τ₁, -⟩ := ArtinAllFieldsProofs.DiagonalDatumLift.lies_ex hE₁ E₁.val
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by have := (b.symm τ₁).2.isLt; omega⟩
  exact ArtinAllFieldsProofs.DiagonalDatumLift.lift ϖ hE ϖ₁ hE₁ X hX X₁ hEE hK b hS e hx st h w ρ hP hd hA
end ArtinAllFieldsProofs.PotentialDiagonalisability

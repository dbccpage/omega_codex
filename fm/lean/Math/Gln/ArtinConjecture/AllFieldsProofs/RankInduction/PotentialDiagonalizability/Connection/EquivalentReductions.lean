import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.FamilyReductions
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusConjugateLift.Lift
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusConjugateLift.ChangeOfBasis
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem related_of_red_equiv (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (h h' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) (hP' : X.ExactPositionPoint st h')
    (hQ : (X.sf n st).SameLatticeChain (X.red st h) (X.red st h')) (ρ ρ' : LRep p n) :
    IsAttachedToBreuilKisinPoint B.M ϖ X st h ρ → IsAttachedToBreuilKisinPoint B.M ϖ X st h' ρ' → ConnectsWithin B.M ρ ρ' := by
  intro a1 a2
  obtain ⟨h'', C, hP'', hred, hC, hmat⟩ := ArtinAllFieldsProofs.FrobeniusConjugateBasisChange.liftEq B X st hX h h' hP hP' hQ
  have a3 : IsAttachedToBreuilKisinPoint B.M ϖ X st h'' ρ := by
    obtain ⟨E', fE', hE', δ, H, d, hR, a⟩ := a1
    obtain ⟨δ', d', hR', a'⟩ :=
      ArtinAllFieldsProofs.FrobeniusConjugateBasisChange.datConj B.𝒦 B.M hE' ϖ X.u1 (X.mat st h) C hC δ H ρ d hR a
    exact ⟨E', fE', hE', δ', H, by rw [hmat]; exact d', hR', a'⟩
  have hF : (X.sf n st).IsFamilyEndpoints (X.red st h'') (X.red st h') := by
    rw [hred]; exact SpecialFibreDatum.isFamilyEndpoints_refl _ hP'.2.1
  exact connectsWithin_of_family B ϖ hE X hX st h'' h' hP'' hP' hF ρ ρ' a3 a2
end ArtinAllFieldsProofs.PotentialDiagonalisability

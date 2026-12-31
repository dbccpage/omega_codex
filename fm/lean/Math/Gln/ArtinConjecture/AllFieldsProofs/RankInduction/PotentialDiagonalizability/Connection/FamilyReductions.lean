import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.FamilyDomain
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.FibresRelated
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.DatumUniqueness
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.Main
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem connectsWithin_of_family (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (h h' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) (hP' : X.ExactPositionPoint st h')
    (hF : (X.sf n st).IsFamilyEndpoints (X.red st h) (X.red st h')) (ρ ρ' : LRep p n) :
    IsAttachedToBreuilKisinPoint B.M ϖ X st h ρ → IsAttachedToBreuilKisinPoint B.M ϖ X st h' ρ' → ConnectsWithin B.M ρ ρ' := by
  intro hA hA'
  obtain ⟨A, _, _, S, δ, H, δ₀, δ₁, hR, ho0, ho1, hd0, hd1, hR0, hR1⟩ :=
    l7famDom B ϖ hE X hX st h h' hP hP' hF
  have : FiniteDimensional ℚ_[p] (S.fld S.x0) := S.fin S.x0
  have : FiniteDimensional ℚ_[p] (S.fld S.x1) := S.fin S.x1
  obtain ⟨⟨ρ₀, a0⟩, -⟩ := exists_isAttachedWithin_and_connectsWithin B ϖ hE (S.le S.x0) (lamOfK n st) δ₀ H hR0
  obtain ⟨⟨ρ₁, a1⟩, -⟩ := exists_isAttachedWithin_and_connectsWithin B ϖ hE (S.le S.x1) (lamOfK n st) δ₁ H hR1
  have r01 : ConnectsWithin B.M ρ₀ ρ₁ :=
    connectsWithin_of_fibres B ϖ hE (lamOfK n st) S δ H hR S.x0 S.x1 δ₀ δ₁ ho0 ho1 ρ₀ ρ₁ a0 a1
  have b0 : IsAttachedToBreuilKisinPoint B.M ϖ X st h ρ₀ := ⟨S.fld S.x0, S.fin S.x0, S.le S.x0, δ₀, H, hd0, hR0, a0⟩
  have b1 : IsAttachedToBreuilKisinPoint B.M ϖ X st h' ρ₁ := ⟨S.fld S.x1, S.fin S.x1, S.le S.x1, δ₁, H, hd1, hR1, a1⟩
  have r0 : ConnectsWithin B.M ρ ρ₀ := datUniq B ϖ hE X hX st h hP ρ ρ₀ hA b0
  have r1 : ConnectsWithin B.M ρ₁ ρ' := datUniq B ϖ hE X hX st h' hP' ρ₁ ρ' b1 hA'
  exact Relation.ReflTransGen.trans (Relation.ReflTransGen.trans r0 r01) r1
end ArtinAllFieldsProofs.PotentialDiagonalisability

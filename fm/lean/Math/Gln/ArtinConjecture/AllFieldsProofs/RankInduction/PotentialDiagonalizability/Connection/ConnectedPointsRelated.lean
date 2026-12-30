import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.FamilyReductions
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.EquivalentReductions
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.PointData.Lifting
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.PointData.DatumOfPoint
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.Main
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.SpecialFibreSolvability.SolvableTuples
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem connCls (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (h h' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) (hP' : X.ExactPositionPoint st h')
    (hc : (X.sf n st).Conn (X.red st h) (X.red st h')) (ρ ρ' : LRep p n) :
    IsAttachedToBreuilKisinPoint B.M ϖ X st h ρ → IsAttachedToBreuilKisinPoint B.M ϖ X st h' ρ' → ConnectsWithin B.M ρ ρ' := by
  intro hA hA'
  have key : ∀ a, (X.sf n st).Conn a (X.red st h') → ∀ t : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E), X.ExactPositionPoint st t →
      X.red st t = a → ∀ σ : LRep p n, IsAttachedToBreuilKisinPoint B.M ϖ X st t σ → ConnectsWithin B.M σ ρ' := by
    intro a hcc
    induction hcc using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro t ht e σ hσ
      refine connectsWithin_of_family B ϖ hE X hX st t h' ht hP' ?_ σ ρ' hσ hA'
      rw [e]
      exact PadicHodge.SpecialFibreDatum.isFamilyEndpoints_refl _ hP'.2.1
    | @head a b hab hbc ih =>
      intro t ht e σ hσ
      subst e
      have hsb : (X.sf n st).Sol b := ArtinAllFieldsProofs.SpecialFibreSolvable.solStep _ ht.2.1 hab
      obtain ⟨t', ht', e'⟩ := liftPt B ϖ hE X hX st b hsb
      obtain ⟨δ, H, hd, hr⟩ := ptDat B ϖ hE X hX st t' ht'
      obtain ⟨⟨τ, hτ⟩, -⟩ := exists_isAttachedWithin_and_connectsWithin B ϖ hE (le_refl E) (lamOfK n st) δ H hr
      have hB : IsAttachedToBreuilKisinPoint B.M ϖ X st t' τ := ⟨E, inferInstance, le_refl E, δ, H, hd, hr, hτ⟩
      have h2 := ih t' ht' e' τ hB
      refine Relation.ReflTransGen.trans ?_ h2
      subst e'
      rcases hab with q | f | f
      · exact related_of_red_equiv B ϖ hE X hX st t t' ht ht' q σ τ hσ hB
      · exact connectsWithin_of_family B ϖ hE X hX st t t' ht ht' f σ τ hσ hB
      · exact connectsWithin_symm B.M (connectsWithin_of_family B ϖ hE X hX st t' t ht' ht f τ σ hB hσ)
  exact key _ hc h hP rfl ρ hA
end ArtinAllFieldsProofs.PotentialDiagonalisability

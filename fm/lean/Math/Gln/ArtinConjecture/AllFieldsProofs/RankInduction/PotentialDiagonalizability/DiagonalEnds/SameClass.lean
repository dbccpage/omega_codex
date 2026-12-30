import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.UnbrokenChains
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.DiagonalSolutionsEquivalent
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.ConnectedPointsRelated
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DiagonalEndComparison.ColumnSumMoves
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem diagEndSame (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ)
    (h h' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) (hP' : X.ExactPositionPoint st h')
    (w w' : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) (hd : (X.sf n st).IsDiagonalChain w (X.red st h))
    (hd' : (X.sf n st).IsDiagonalChain w' (X.red st h')) (hf : ∀ ψ : SpecialFibreComponents E, frobeniusInvComponent ψ ≠ ψ)
    (hs : Relation.ReflTransGen (PhiModuleTheory.P.Step p frobeniusInvComponent (PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) fun _ _ => 1))
      (PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) w) (PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) w'))
    (ρ ρ' : LRep p n) : IsAttachedToBreuilKisinPoint B.M ϖ X st h ρ → IsAttachedToBreuilKisinPoint B.M ϖ X st h' ρ' → ConnectsWithin B.M ρ ρ' := by
  intro a a'
  obtain ⟨z, z1, z2, z3⟩ :=
    ArtinAllFieldsProofs.ColumnSumUnitMoves.related_of_columnSum_steps X st w w' hf hs (X.red st h) hd hP.2.1
  exact connCls B ϖ hE X hX st h h' hP hP'
    (z3.tail (.inl (diagSame X st w' z (X.red st h') z1 hd' z2 hP'.2.1))) ρ ρ' a a'
end ArtinAllFieldsProofs.PotentialDiagonalisability

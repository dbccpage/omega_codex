import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.Naturality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem senOperatorEquivariance_holds_atEveryPrime : SenOperatorEquivarianceAtEveryPrime p := by
  intro hp X X' a a' T T' ι H hH hι hT hT' f hf
  obtain ⟨I, _, _, H1, ν, B, d, hD, rfl⟩ := hf
  have hD' : Dat p a' (H ⊓ H1) (fun y => ν (ι y)) B := by
    refine ⟨alg_open_inf p hH hD.1, alg_rep_mono p hD.2.1 inf_le_right, fun σ hσ y i => ?_⟩
    show ν (ι (a' σ y)) i = ∑ i', B σ i i' * ν (ι y) i'
    rw [hι σ (Subgroup.mem_inf.1 hσ).1 y]
    exact hD.2.2 σ (Subgroup.mem_inf.1 hσ).2 (ι y) i
  obtain ⟨Θ, hΘ, hTΘ⟩ := exists_senDerivMatrix_of_datum_atEveryPrime p hp hT hD
  obtain ⟨Θ', hΘ', hTΘ'⟩ := exists_senDerivMatrix_of_datum_atEveryPrime p hp hT' hD'
  have e : Θ' = Θ := alg_deriv_eq p (alg_open_inf p hH hD.1) le_rfl inf_le_right hΘ' hΘ
  refine ⟨⟨I, inferInstance, inferInstance, H ⊓ H1, _, B, d, hD', rfl⟩, ?_⟩
  have hco : co p d ν ∘ ι = co p d (fun y => ν (ι y)) := rfl
  rw [hco, hTΘ', hTΘ, e]
  rfl

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra

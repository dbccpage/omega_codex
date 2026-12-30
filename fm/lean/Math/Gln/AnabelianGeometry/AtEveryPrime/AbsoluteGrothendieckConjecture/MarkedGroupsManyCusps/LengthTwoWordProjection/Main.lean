import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.LengthTwoWordProjection.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.JetDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements

namespace AbsoluteGrothendieck.MagnusFoxCusps.LengthTwoWordProjection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices
  AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities MvPowerSeries

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem g4n_main_atEveryPrime : G4N_Cut_atEveryPrime p := by
  intro hFOX hprojDerivVanish hNAT H0 V _ _ _ _ _ _ ρ g m α β x e hP μ A Θ hμ hA hΘ y hy
  have hp2 : 2 ≤ p := hP.1
  have hp3 : 2 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨H, a, U, hF⟩ := hFOX H0 V ρ g m α β x e hP
  have hMod : isSemilinearModuleData p H a U := hF.2.1.1
  obtain ⟨-, C, hTh⟩ := existsBoundedActionDerivative_holds_atEveryPrime p hp3 H a U hMod
  obtain ⟨Th, hThm, -, hThd⟩ := hTh 0
  have hJ := jetOfDerivIsDeriv_holds_atEveryPrime p hp2 H a U 0 Th hMod hThm hThd
  set cc := sharpRootEpsilonSubOneAtEveryPrime p hp2 0 with hcc
  have hint : ∀ σ ∈ H, ∀ j i, ∑ i', padicIntToComplexPadic p (keptWordProjection p (g * 2) j i') * repMatrixComplexPadic p A σ i' i =
      ∑ j', repMatrixComplexPadic p (foxJetMatrix p a U) σ j j' * padicIntToComplexPadic p (keptWordProjection p (g * 2) j' i) := by
    intro σ hσ j i
    have h2 := sum_keptWordProjection_mul p (g * 2) (fun i' => repMatrixComplexPadic p A σ i' i) j
    have h3 := sum_mul_keptWordProjection p (g * 2) (fun j' => repMatrixComplexPadic p (foxJetMatrix p a U) σ j j') i
    rw [h2, h3]
    have h4 := congrArg (padicIntToComplexPadic p) (keptWordProjection_intertwines_foxJetMatrix p hF hμ hA ⟨σ, hF.1 hσ⟩ hσ j i)
    simp only [apply_ite (padicIntToComplexPadic p), map_zero] at h4
    exact h4
  have hNat := hNAT (nonemptyWordLe (g * 2 + m) 2) (nonemptyWordLe (g * 2 + m) 2) H H0 H (repMatrixComplexPadic p A)
    (repMatrixComplexPadic p (foxJetMatrix p a U)) Θ (foxJetOfDeriv p cc Th) (keptWordProjection p (g * 2)) hMod.1 hF.1 le_rfl hint
    hΘ hJ
  have hrow : ∀ j i, isKeptWord (g * 2) j.1 = true → isKeptWord (g * 2) i.1 = true →
      Θ j i = foxJetOfDeriv p cc Th j i := by
    intro j i hj hi
    have h1 := hNat j i
    have h2 := sum_keptWordProjection_mul p (g * 2) (fun i' => Θ i' i) j
    have h3 := sum_mul_keptWordProjection p (g * 2) (fun j' => foxJetOfDeriv p cc Th j j') i
    rw [h2, h3, if_pos hj, if_pos hi] at h1
    exact h1
  have h11 : ∀ i0 j0, Θ (wordOfLetter i0) (wordOfLetter j0) = senMatrixConstTerm p Th i0 j0 := by
    intro i0 j0
    rw [hrow _ _ (isKeptWord_wordOfLetter _ _) (isKeptWord_wordOfLetter _ _)]
    exact foxJetOfDeriv_singleton_singleton (p := p) (c := cc) (Th := Th) (w := wordOfLetter i0) (w' := wordOfLetter j0) rfl rfl
  have h21 : ∀ (k : Fin (g * 2)) i0 j0, Θ (wordOfPair (ab m k) i0) (wordOfLetter j0) =
      senMatrixLinearCoeff p cc Th (ab m k) i0 j0 := by
    intro k i0 j0
    rw [hrow _ _ (isKeptWord_wordOfPair_handle _ _) (isKeptWord_wordOfLetter _ _)]
    exact foxJetOfDeriv_pair_singleton (p := p) (c := cc) (Th := Th) (w := wordOfPair (ab m k) i0)
      (w' := wordOfLetter j0) rfl rfl
  have hPe : lengthOneBlock p Θ = senMatrixConstTerm p Th := by
    ext i0 j0
    exact h11 i0 j0
  have hy' : ∀ j, ∑ i, y i * senMatrixConstTerm p Th i j = 0 := by
    intro j
    have := congrFun hy j
    rw [hPe] at this
    simpa [Matrix.vecMul, dotProduct] using this
  obtain ⟨hyc, hcore⟩ := hprojDerivVanish H0 V ρ g m α β x e hP hp2 H a U hF 0 Th hThm hThd y hy'
  refine ⟨hyc, ?_⟩
  have hD : degreeRaisingContraction p Θ y = firstOrderMatrixCombination p cc Th y := by
    ext i0 j0
    simp only [degreeRaisingContraction, firstOrderMatrixCombination, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases eq_handle_or_eq_cusp l with ⟨k, rfl⟩ | ⟨c, rfl⟩
    · rw [h21 k i0 j0]
    · rw [hyc c, zero_mul, zero_mul]
  rw [hPe, hD]
  exact hcore

end

end AbsoluteGrothendieck.MagnusFoxCusps.LengthTwoWordProjection

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.JetStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo

theorem proj_contraction_proj_eq_zero_of_jet (p : ℕ) [Fact p.Prime] (ha : magnusActionEqJetMatrix p) (hb : jetOfDerivIsDeriv p)
    (hc : derivEqOfAgreeOnOpen p) : projContractionProjEqZero p := by
  intro hC hA0 H0 V _ _ _ _ _ _ g gen ρ e μ A Θ hg y hy
  obtain ⟨hp, hyp, hμ, hA, hΘ⟩ := hg
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨H, a, U, hF⟩ := hA0 H0 V g gen ρ e hp hyp
  obtain ⟨-, C, hTh⟩ := existsBoundedActionDerivative_holds p hp3 H a U hF.2.2.1
  obtain ⟨Th, hThm, -, hThd⟩ := hTh 0
  have hJ := hb hp H a U 0 Th hF.2.2.1 hThm hThd
  have hAJ : ∀ σ ∈ H, repMatrixComplexPadic p A σ = repMatrixComplexPadic p (foxJetMatrix p a U) σ := by
    intro σ hσ
    have h1 := ha H0 V g gen ρ e μ A hp hyp hμ hA H a U hF ⟨σ, hF.2.1 hσ⟩ hσ
    funext i j
    simp only [repMatrixComplexPadic]
    rw [show A σ = A ((⟨σ, hF.2.1 hσ⟩ : H0) : padicInertiaSubgroup p) from rfl, h1]
  have heq : Θ = foxJetOfDeriv p (sharpRootEpsilonSubOne p hp 0) Th :=
    hc _ H H0 _ _ Θ _ hF.1 hF.2.1 hAJ hΘ hJ
  subst heq
  have hP : lengthOneBlock p (foxJetOfDeriv p (sharpRootEpsilonSubOne p hp 0) Th) = senMatrixConstTerm p Th := rfl
  have hD : degreeRaisingContraction p (foxJetOfDeriv p (sharpRootEpsilonSubOne p hp 0) Th) y =
      ∑ l, y l • senMatrixLinearCoeff p (sharpRootEpsilonSubOne p hp 0) Th l := by
    funext i j
    simp only [degreeRaisingContraction, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  have hy' : ∀ j, ∑ i, y i * senMatrixConstTerm p Th i j = 0 := by
    intro j
    have := congrFun hy j
    rw [hP] at this
    simpa [Matrix.vecMul, dotProduct] using this
  rw [hP, hD]
  exact hC H0 V g gen ρ e hp hyp H a U hF 0 Th hThm hThd y hy'

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top

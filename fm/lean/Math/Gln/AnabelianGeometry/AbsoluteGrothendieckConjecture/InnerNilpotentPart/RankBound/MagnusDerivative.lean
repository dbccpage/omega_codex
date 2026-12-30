import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.FoxModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.ActionDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.ActionCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.JetDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeUnique
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists

namespace AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities AbsoluteGrothendieck.SenOperatorOnFunctions Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def rk_H {V : Type} {h : ℕ} (μ : V → List (Fin h) → ℤ_[p]) (r : Fin h → ℂ_[p]) : V → ℂ_[p] :=
  fun v => ∑ j, r j * padicIntToComplexPadic p (μ v [j])
def rk_Q {V : Type} {h : ℕ} (μ : V → List (Fin h) → ℤ_[p]) (y κ : Fin h → ℂ_[p]) : V → ℂ_[p] :=
  fun v => ∑ k, ∑ l, y k * κ l * padicIntToComplexPadic p (μ v [k, l])
def rk_d {h : ℕ} (r y κ : Fin h → ℂ_[p]) (w : nonemptyWordLe h 2) : ℂ_[p] :=
  match w.1 with
  | [j] => r j
  | [k, l] => y k * κ l
  | _ => 0

theorem rk_read (hp2 : p ≠ 2) {B : ClosedSurfaceGroupGalois.L0.Base p} (c : ClosedSurfaceGroupGalois.L0.Cap p B)
    {h : ℕ} {b : Fin h → (⊤ : Subgroup c.F)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h)} {rh : Fin h → padicIntMvPowerSeries p h} {s : Fin h → ℂ_[p]}
    {π : Equiv.Perm (Fin h)} (hF : foxData p c b a U rh s π)
    (T0 : Fin h × (Fin h →₀ ℕ) → Fin h × (Fin h →₀ ℕ) → ℂ_[p]) (hM0 : isNullColMatrix T0)
    (hD0 : isSenDerivMatrix p B.H0 (rescaledActionMatrix p hp2 a U 0) T0) (T : Module.End ℂ_[p] (c.F → ℂ_[p]))
    (hT : IsSen p (ac p c.ρ) T) : ∃ μ : c.F → List (Fin h) → ℤ_[p], IsMagnusSeries₂ p b μ ∧
      (∀ r : Fin h → ℂ_[p], T (rk_H p μ r) = rk_H p μ (r ᵥ* senMatrixConstTerm p T0)) ∧
      ∀ y κ : Fin h → ℂ_[p], y ᵥ* senMatrixConstTerm p T0 = 0 → κ ᵥ* senMatrixConstTerm p T0 = κ →
        T (rk_Q p μ y κ) = rk_Q p μ y κ + rk_H p μ (κ ᵥ* firstOrderMatrixCombination p (sharpRootEpsilonSubOne p hp2 0) T0 y) := by
  classical
  obtain ⟨⟨-, hH0, hF1, -, hAct, -⟩, -, -⟩ := c.hyp
  have hB : AbsoluteGrothendieck.MagnusFoxCusps.Top.IsFreeProPContinuousAction p B.H0 c.F c.ρ b := ⟨hp2, hH0, hF1, hF.free, hAct⟩
  obtain ⟨μ, hμ⟩ := magnusIdentityOne_freeBasis_holds p B.H0 c.F c.ρ h b hB
  obtain ⟨A, hA⟩ := magnusCoordRepAnyBasis_holds p B.H0 c.F c.ρ h b hB μ hμ 2
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative p _ B.H0 A hp2 hH0 hA.2.2
  have hJ := jetOfDerivIsDeriv_holds p hp2 B.H0 a U 0 T0 hF.mod hM0 hD0
  have hAJ : ∀ σ ∈ B.H0, repMatrixComplexPadic p A σ = repMatrixComplexPadic p (foxJetMatrix p a U) σ := by
    intro σ hσ
    obtain ⟨hc0, hc1⟩ := hF.magnusAuxiliaryRingMap ⟨σ, hσ⟩ μ hμ
    have ev : ∀ j w, A σ w (wordOfLetter j) = μ (c.ρ ⟨σ, hσ⟩ (b j : c.F)) w.1 := fun j w =>
      (magnus_act_basis_eq_column p hμ hA ⟨σ, hσ⟩ j w).symm
    have e11 : ∀ l j, A σ (wordOfLetter l) (wordOfLetter j) = MvPowerSeries.coeff 0 (U σ l j) := fun l j => by
      rw [ev]; exact (hc0 l j).symm
    funext w w'
    refine congrArg (padicIntToComplexPadic p) ?_
    rcases nonemptyWordLe_two_cases w with ⟨l, rfl⟩ | ⟨k, l, rfl⟩ <;> rcases nonemptyWordLe_two_cases w' with ⟨j, rfl⟩ | ⟨m, j, rfl⟩
    · exact e11 l j
    · exact hA.2.1 σ _ _ (by simp [wordOfLetter, wordOfPair])
    · rw [ev]; exact (hc1 k l j).symm
    · have e22 : A σ (wordOfPair k l) (wordOfPair m j) =
          A σ (wordOfLetter k) (wordOfLetter m) * A σ (wordOfLetter l) (wordOfLetter j) := ig2_key p hμ hA ⟨σ, hσ⟩ k l m j
      rw [e22, e11, e11, hF.cst σ hσ k m, mul_comm]
      rfl
  have hΘJ := derivEqOfAgreeOnOpen_holds p _ B.H0 B.H0 _ _ Θ _ hH0 le_rfl hAJ hΘ hJ
  have h11 : ∀ i j, Θ (wordOfLetter i) (wordOfLetter j) = senMatrixConstTerm p T0 i j := fun i j => by rw [hΘJ]; rfl
  have h21 : ∀ k l j, Θ (wordOfPair k l) (wordOfLetter j) = senMatrixLinearCoeff p (sharpRootEpsilonSubOne p hp2 0) T0 k l j := fun k l j => by
    rw [hΘJ]; rfl
  obtain ⟨h12, h22⟩ := derivative_wordOfPair_eq_tensor_sum p hμ hA hΘ
  simp only [lengthOneBlock, h11] at h22
  have hDat : Dat p (ac p c.ρ) B.H0 (fun v (w : nonemptyWordLe h 2) => μ v w.1) A :=
    ⟨hH0, hA.2.2, fun σ hσ v w => by
      simp only [ac, dif_pos hσ]
      exact hA.1 ⟨σ, hσ⟩ v w⟩
  have hS := hT _ B.H0 _ A Θ hDat hΘ
  have hco : ∀ (d : nonemptyWordLe h 2 → ℂ_[p]) (v : c.F), co p d (fun v (w : nonemptyWordLe h 2) => μ v w.1) v =
      ∑ j, d (wordOfLetter j) * padicIntToComplexPadic p (μ v [j]) + ∑ k, ∑ l, d (wordOfPair k l) * padicIntToComplexPadic p (μ v [k, l]) :=
    fun d v => by rw [co, sum_nonemptyWordLe_two]; rfl
  have d1 : ∀ (r y κ : Fin h → ℂ_[p]) j, rk_d p r y κ (wordOfLetter j) = r j := fun _ _ _ _ => rfl
  have d2 : ∀ (r y κ : Fin h → ℂ_[p]) k l, rk_d p r y κ (wordOfPair k l) = y k * κ l := fun _ _ _ _ _ => rfl
  refine ⟨μ, hμ, fun r => ?_, fun y κ hy hκ => ?_⟩
  · have e : rk_H p μ r = co p (rk_d p r 0 0) (fun v (w : nonemptyWordLe h 2) => μ v w.1) := funext fun v => by
      simp [hco, d1, d2, rk_H]
    rw [e, hS]
    funext v
    simp [hco, sum_nonemptyWordLe_two, d1, d2, rk_H, h11, h12, vecMul, dotProduct]
  · have e : rk_Q p μ y κ = co p (rk_d p 0 y κ) (fun v (w : nonemptyWordLe h 2) => μ v w.1) := funext fun v => by
      simp [hco, d1, d2, rk_Q]
    rw [e, hS, ← e]
    funext v
    have hy' : ∀ j, ∑ i, y i * senMatrixConstTerm p T0 i j = 0 := fun j => congrFun hy j
    have hκ' : ∀ j, ∑ i, κ i * senMatrixConstTerm p T0 i j = κ j := fun j => congrFun hκ j
    have e1 : ∀ j, ∑ w, rk_d p 0 y κ w * Θ w (wordOfLetter j) = (κ ᵥ* firstOrderMatrixCombination p (sharpRootEpsilonSubOne p hp2 0) T0 y) j := by
      intro j
      simp only [sum_nonemptyWordLe_two, d1, d2, h21, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, vecMul,
        dotProduct, firstOrderMatrixCombination, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∀ j m, ∑ w, rk_d p 0 y κ w * Θ w (wordOfPair j m) = y j * κ m := by
      intro j m
      simp only [sum_nonemptyWordLe_two, d1, d2, h22, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, mul_add,
        Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, one_mul, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm (f := fun i l => if i = j then y i * κ l * senMatrixConstTerm p T0 l m else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have a1 : ∑ i, y i * κ m * senMatrixConstTerm p T0 i j = κ m * ∑ i, y i * senMatrixConstTerm p T0 i j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have a2 : ∑ l, y j * κ l * senMatrixConstTerm p T0 l m = y j * ∑ l, κ l * senMatrixConstTerm p T0 l m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [a1, a2, hy', hκ', mul_zero, zero_add]
    rw [hco]
    simp only [e1, e2, Pi.add_apply, rk_Q, rk_H]
    ring
end
end AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo

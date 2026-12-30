import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.LengthTwoWordProjection.Projection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.ActionDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.JetDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator

namespace AbsoluteGrothendieck.MagnusFoxCusps.LengthTwoWordProjection

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices
  AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem keptWordProjection_intertwines_foxJetMatrix {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] {g m : ℕ}
    {α β : Fin g → V} {x : Fin (m + 1) → V} {ρ : H0 →* MulAut V} {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) (padicIntMvPowerSeries p (g * 2 + m))}
    {μ : V → List (Fin (g * 2 + m)) → ℤ_[p]}
    {A : padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2 + m) 2) (nonemptyWordLe (g * 2 + m) 2) ℤ_[p]}
    (hF : FoxMagnusCoordinates p ρ α β x H a U) (hμ : IsMagnusSeries₂ p (bs α β x) μ) (hA : isMagnusCoordAction p ρ μ 2 A)
    (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ H) (j i : nonemptyWordLe (g * 2 + m) 2) :
    (if isKeptWord (g * 2) j.1 = true then A σ j i else 0) =
      (if isKeptWord (g * 2) i.1 = true then foxJetMatrix p a U σ j i else 0) := by
  obtain ⟨hN1, hN2, hN3, hN4, -⟩ := hF.2.1.2.1 (σ : padicInertiaSubgroup p) hσ
  obtain ⟨hc0, hc1⟩ := (hF.2.2 σ hσ).2 μ hμ
  have ev : ∀ c w, A σ w (wordOfLetter c) = μ (ρ σ (bs α β x c : V)) w.1 := fun c w =>
    (magnus_act_basis_eq_column p hμ hA σ c w).symm
  have e11 : ∀ l j, A σ (wordOfLetter l) (wordOfLetter j) = coeff 0 (U σ l j) := by
    intro l j
    rw [ev]
    exact (hc0 l j).symm
  have e21 : ∀ k l j, A σ (wordOfPair (ab m k) l) (wordOfLetter j) =
      coeff (Finsupp.single (ab m k) 1) (U σ l j) := by
    intro k l j
    rw [ev]
    exact (hc1 k l j).symm
  have e12 : ∀ l m' j, A σ (wordOfLetter l) (wordOfPair m' j) = 0 := fun l m' j =>
    hA.2.1 σ _ _ (by simp [wordOfLetter, wordOfPair])
  have e22 := ig2_key p hμ hA σ
  rcases nonemptyWordLe_two_cases j with ⟨l, rfl⟩ | ⟨k, l, rfl⟩ <;>
    rcases nonemptyWordLe_two_cases i with ⟨j0, rfl⟩ | ⟨m', j0, rfl⟩
  · rw [isKeptWord_wordOfLetter, isKeptWord_wordOfLetter, if_pos rfl, if_pos rfl, e11,
      g4b_jet11 (p := p) (a := a) (U := U) (σ := (σ : padicInertiaSubgroup p)) (w := wordOfLetter l)
        (w' := wordOfLetter j0) rfl rfl]
  · rw [isKeptWord_wordOfLetter, if_pos rfl, e12,
      g4b_jet12 (p := p) (a := a) (U := U) (σ := (σ : padicInertiaSubgroup p)) (w := wordOfLetter l)
        (w' := wordOfPair m' j0) rfl rfl]
    simp
  · rcases eq_handle_or_eq_cusp k with ⟨k', rfl⟩ | ⟨c, rfl⟩
    · rw [isKeptWord_wordOfPair_handle, isKeptWord_wordOfLetter, if_pos rfl, if_pos rfl, e21,
        g4b_jet21 (p := p) (a := a) (U := U) (σ := (σ : padicInertiaSubgroup p))
          (w := wordOfPair (ab m k') l) (w' := wordOfLetter j0) rfl rfl]
    · rw [isKeptWord_wordOfPair_cusp, isKeptWord_wordOfLetter, if_neg Bool.false_ne_true, if_pos rfl,
        g4b_jet21 (p := p) (a := a) (U := U) (σ := (σ : padicInertiaSubgroup p))
          (w := wordOfPair (cu g c) l) (w' := wordOfLetter j0) rfl rfl, hN4 l j0 _ c (by simp)]
  · rcases eq_handle_or_eq_cusp k with ⟨k', rfl⟩ | ⟨c, rfl⟩ <;>
      rcases eq_handle_or_eq_cusp m' with ⟨m'', rfl⟩ | ⟨c', rfl⟩
    · rw [isKeptWord_wordOfPair_handle, isKeptWord_wordOfPair_handle, if_pos rfl, if_pos rfl, e22, e11, e11,
        g4b_jet22 (p := p) (a := a) (U := U) (σ := (σ : padicInertiaSubgroup p))
          (w := wordOfPair (ab m k') l) (w' := wordOfPair (ab m m'') j0) rfl rfl, hN2 k' m'']
      ring
    · rw [isKeptWord_wordOfPair_handle, isKeptWord_wordOfPair_cusp, if_pos rfl, if_neg Bool.false_ne_true, e22, e11, hN3 k' c',
        zero_mul]
    · rw [isKeptWord_wordOfPair_cusp, isKeptWord_wordOfPair_handle, if_neg Bool.false_ne_true, if_pos rfl,
        g4b_jet22 (p := p) (a := a) (U := U) (σ := (σ : padicInertiaSubgroup p))
          (w := wordOfPair (cu g c) l) (w' := wordOfPair (ab m m'') j0) rfl rfl, hN1 m'' c, mul_zero]
    · rw [isKeptWord_wordOfPair_cusp, isKeptWord_wordOfPair_cusp, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]

theorem g4n_main : G4N_Cut p := by
  intro hFOX hprojDerivVanish hNAT H0 V _ _ _ _ _ _ ρ g m α β x e hP μ A Θ hμ hA hΘ y hy
  have hp2 : p ≠ 2 := hP.1
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨H, a, U, hF⟩ := hFOX H0 V ρ g m α β x e hP
  have hMod : isSemilinearModuleData p H a U := hF.2.1.1
  obtain ⟨-, C, hTh⟩ := existsBoundedActionDerivative_holds p hp3 H a U hMod
  obtain ⟨Th, hThm, -, hThd⟩ := hTh 0
  have hJ := jetOfDerivIsDeriv_holds p hp2 H a U 0 Th hMod hThm hThd
  set cc := sharpRootEpsilonSubOne p hp2 0 with hcc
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

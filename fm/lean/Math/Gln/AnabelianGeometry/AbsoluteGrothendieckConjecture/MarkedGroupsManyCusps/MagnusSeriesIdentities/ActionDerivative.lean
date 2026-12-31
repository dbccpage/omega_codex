import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeDerivation

namespace AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Magnus

variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] {R : ℕ}
  {b : Fin R → (⊤ : Subgroup V)} {ρ : H0 →* MulAut V} {μ : V → List (Fin R) → ℤ_[p]}
  {A : padicInertiaSubgroup p → Matrix (nonemptyWordLe R 2) (nonemptyWordLe R 2) ℤ_[p]}

theorem magnus_act_basis_eq_column (hμ : IsMagnusSeries₂ p b μ) (hA : isMagnusCoordAction p ρ μ 2 A) (σ : H0)
    (c : Fin R) (w : nonemptyWordLe R 2) :
    μ (ρ σ (b c : V)) w.1 = A σ w (wordOfLetter c) := by
  rw [hA.1 σ _ w, hμ.2.2.2 c, sum_nonemptyWordLe_two]
  simp [wordSeriesOnePlusX, wordOfLetter_val, wordOfPair_val]

theorem ig2_key (hμ : IsMagnusSeries₂ p b μ) (hA : isMagnusCoordAction p ρ μ 2 A) (σ : H0)
    (i l j m : Fin R) :
    A σ (wordOfPair i l) (wordOfPair j m) = A σ (wordOfLetter i) (wordOfLetter j) * A σ (wordOfLetter l) (wordOfLetter m) := by
  have ev1 : ∀ c a, μ (ρ σ (b c : V)) [a] = A σ (wordOfLetter a) (wordOfLetter c) :=
    fun c a => magnus_act_basis_eq_column p hμ hA σ c (wordOfLetter a)
  have ev2 : ∀ c a a', μ (ρ σ (b c : V)) [a, a'] = A σ (wordOfPair a a') (wordOfLetter c) :=
    fun c a a' => magnus_act_basis_eq_column p hμ hA σ c (wordOfPair a a')
  have e1 := hA.1 σ ((b j : V) * (b m : V)) (wordOfPair i l)
  rw [map_mul, hμ.2.2.1, hμ.2.2.1, sum_nonemptyWordLe_two] at e1
  simp only [hμ.2.2.2] at e1
  simp [wordSeriesMul, Finset.sum_range_succ, wordSeriesOnePlusX, wordOfLetter_val, wordOfPair_val, hμ.2.1, ev1, ev2,
    mul_add, Finset.sum_add_distrib] at e1
  linear_combination -e1

theorem magnusAction_map_concat_length_two (hμ : IsMagnusSeries₂ p b μ) (hA : isMagnusCoordAction p ρ μ 2 A) :
    ∀ σ ∈ H0, ∀ x y, infiniteMatrixMulVec p (repMatrixComplexPadic p A σ) (intStructureBilinear p (concatStructureConst R 2) x y) =
      intStructureBilinear p (concatStructureConst R 2) (infiniteMatrixMulVec p (repMatrixComplexPadic p A σ) x)
        (infiniteMatrixMulVec p (repMatrixComplexPadic p A σ) y) := by
  intro σ hσ x y
  have hK : ∀ i l j m, A σ (wordOfPair i l) (wordOfPair j m) =
      A σ (wordOfLetter i) (wordOfLetter j) * A σ (wordOfLetter l) (wordOfLetter m) :=
    ig2_key p hμ hA ⟨σ, hσ⟩
  have hT : ∀ i j m, A σ (wordOfLetter i) (wordOfPair j m) = 0 := fun i j m =>
    hA.2.1 σ _ _ (by simp [wordOfLetter_val, wordOfPair_val])
  funext w
  rcases nonemptyWordLe_two_cases w with ⟨i, rfl⟩ | ⟨i, l, rfl⟩
  · rw [concatStructureConst_w1]
    simp only [infiniteMatrixMulVec_eq_sum, sum_nonemptyWordLe_two, concatStructureConst_w1, concatStructureConst_w2, repMatrixComplexPadic, padicIntToComplexPadic, hT,
      map_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  · rw [concatStructureConst_w2]
    simp only [infiniteMatrixMulVec_eq_sum, sum_nonemptyWordLe_two, concatStructureConst_w1, concatStructureConst_w2, repMatrixComplexPadic, padicIntToComplexPadic, hT, hK,
      map_zero, map_mul, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

end Magnus

theorem derivative_wordOfPair_eq_tensor_sum {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] {R : ℕ}
    {b : Fin R → (⊤ : Subgroup V)} {ρ : H0 →* MulAut V} {μ : V → List (Fin R) → ℤ_[p]}
    {A : padicInertiaSubgroup p → Matrix (nonemptyWordLe R 2) (nonemptyWordLe R 2) ℤ_[p]}
    {Θ : nonemptyWordLe R 2 → nonemptyWordLe R 2 → ℂ_[p]} (hμ : IsMagnusSeries₂ p b μ) (hA : isMagnusCoordAction p ρ μ 2 A)
    (hD : isSenDerivMatrix p H0 (repMatrixComplexPadic p A) Θ) :
      (∀ i j k, Θ (wordOfLetter i) (wordOfPair j k) = 0) ∧
      ∀ i l j k, Θ (wordOfPair i l) (wordOfPair j k) =
        lengthOneBlock p Θ i j * (if l = k then 1 else 0) + (if i = j then 1 else 0) * lengthOneBlock p Θ l k := by
  have hL := senDeriv_leibniz_concatStructureConst p H0 (repMatrixComplexPadic p A) Θ hD (magnusAction_map_concat_length_two p hμ hA)
  have hs : ∀ (j : Fin R) (w : nonemptyWordLe R 2),
      infiniteMatrixMulVec p Θ (Pi.single (wordOfLetter j) 1) w = Θ w (wordOfLetter j) := by
    intro j w
    simp [infiniteMatrixMulVec_eq_sum, Pi.single_apply]
  have hE : ∀ j m w, Θ w (wordOfPair j m) =
      intStructureBilinear p (concatStructureConst R 2) (infiniteMatrixMulVec p Θ (Pi.single (wordOfLetter j) 1))
          (Pi.single (wordOfLetter m) 1) w +
        intStructureBilinear p (concatStructureConst R 2) (Pi.single (wordOfLetter j) 1)
          (infiniteMatrixMulVec p Θ (Pi.single (wordOfLetter m) 1)) w := by
    intro j m w
    rw [← Pi.add_apply, ← hL]
    simp [infiniteMatrixMulVec_eq_sum, sum_nonemptyWordLe_two, concatStructureConst_w1, concatStructureConst_w2, Pi.single_apply, wordOfLetter_inj]
  refine ⟨fun i j m => ?_, fun i l j m => ?_⟩
  · rw [hE, concatStructureConst_w1, concatStructureConst_w1, add_zero]
  · rw [hE, concatStructureConst_w2, concatStructureConst_w2, hs, hs]
    simp [lengthOneBlock, Pi.single_apply, wordOfLetter_inj]

theorem derivTensorSumAnyBasis_holds : DerivTensorSumAnyBasis p := by
  intro H0 V _ _ _ _ _ _ ρ R b μ A Θ hG
  obtain ⟨-, hμ, hA, hD⟩ := hG
  exact derivative_wordOfPair_eq_tensor_sum p hμ hA hD

end

end AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities

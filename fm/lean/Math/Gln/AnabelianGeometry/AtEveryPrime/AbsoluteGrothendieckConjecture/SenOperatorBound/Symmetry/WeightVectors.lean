import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.WeightVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.Eigenforms


namespace AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem eigenform_of_weightVector_atEveryPrime (hp2 : 2 ≤ p) (hL : CovectorEigenformAtEveryPrime p) (hP : PolynomialFunctionStatement p) {H0 : Subgroup (padicInertiaSubgroup p)}
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) {R : ℕ}
    {b : Fin R → (⊤ : Subgroup F)} {μ : F → List (Fin R) → ℤ_[p]} (hPro : ProP p F)
    (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup F) R b) (hμ : IsMagnusSeries₂ p b μ) (H1 : Subgroup (padicInertiaSubgroup p))
    (B : padicInertiaSubgroup p → Matrix (W0 R 4) (W0 R 4) ℤ_[p]) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (hle1 : H1 ≤ H0)
    (hB : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H1 → ∀ (v : F) (w : W0 R 4),
      μ (ρ σ v) w.1 = ∑ w', B σ w w' * μ v w'.1)
    (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (hD : isSenDerivMatrix p H1 (repMatrixComplexPadic p B) Θ)
    (H : Subgroup (padicInertiaSubgroup p)) (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (g : F → ℂ_[p])
    (hg : IsJetFunctional p ⊤ 3 g) (k : ℤ) (hW : HasCyclotomicWeightOn p ρ H k g) :
    (∀ w : W0 R 4, w.1.length = 4 → cubicFunctionCoeff p b g w = 0) ∧
      ∃ k : ℤ, ∀ y, ∑ w, cubicFunctionCoeff p b g w * tt p Θ y w = (k : ℂ_[p]) * ∑ w, cubicFunctionCoeff p b g w * y w := by
  refine ⟨fun w hw => by simp [cubicFunctionCoeff, hw], k, fun y => ?_⟩
  have hW' : HasCyclotomicWeightOn p ρ H k (fun v => ∑ w, cubicFunctionCoeff p b g w * padicIntToComplexPadic p (μ v w.1)) := by
    intro σ hσ v
    simp only [sum_cubicFunctionCoeff_mul_magnus p hP hPro hPicZeroTorsionFree hμ g hg]
    exact hW σ hσ v
  have he := eigenform_of_magnus_combination_weight_atEveryPrime p hp2 hL ρ hμ H1 B hH1 hle1 hB Θ hD H hHo _ k hW'
  simp only [tt, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  have := he w'
  rw [← mul_assoc, ← this, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by ring

end

end AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors

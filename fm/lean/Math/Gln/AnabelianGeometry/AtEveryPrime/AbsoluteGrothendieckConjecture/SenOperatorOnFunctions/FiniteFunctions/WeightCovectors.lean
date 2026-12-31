import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.WeightCovectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthOneEigenvalues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem weight_covector_eigen_senDerivMatrix_atEveryPrime (hp : 2 ≤ p) {I : Type} [Fintype I] [DecidableEq I] (H1 H2 : Subgroup (padicInertiaSubgroup p))
    (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) (hH2 : IsOpen (H2 : Set (padicInertiaSubgroup p)))
    (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (hB : isContinuousPadicRep p H1 B) (Θ : I → I → ℂ_[p])
    (hΘ : isSenDerivMatrix p H1 (repMatrixComplexPadic p B) Θ) (c : I → ℂ_[p]) (k : ℤ)
    (hc : ∀ σ ∈ H2, ∀ j, ∑ i, c i * repMatrixComplexPadic p B σ i j = cyclotomicCharPow p σ k * σ • c j) (j : I) :
    ∑ i, c i * Θ i j = (k : ℂ_[p]) * c j := by
  obtain ⟨-, hD⟩ := derivOfCyclotomicTwist_holds p I H1 H1 B Θ k hH1 le_rfl hB hΘ
  have hc' : ∀ σ ∈ H1, σ ∈ H2 → ∀ j, ∑ i, c i * repMatrixComplexPadic p (cyclotomicTwistRep p B k) σ i j =
      cyclotomicCharPow p σ 0 * σ • c j := by
    intro σ _ hσ j
    have e : ∀ i, repMatrixComplexPadic p (cyclotomicTwistRep p B k) σ i j =
        cyclotomicCharPow p σ (-k) * repMatrixComplexPadic p B σ i j := by
      intro i
      simp only [repMatrixComplexPadic, cyclotomicTwistRep, Matrix.smul_apply, smul_eq_mul]
      exact padicIntToComplexPadic_mul p _ _
    calc ∑ i, c i * repMatrixComplexPadic p (cyclotomicTwistRep p B k) σ i j
        = cyclotomicCharPow p σ (-k) * ∑ i, c i * repMatrixComplexPadic p B σ i j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [e]; ring
      _ = cyclotomicCharPow p σ 0 * σ • c j := by
          rw [hc σ hσ j, ← mul_assoc, alg_chi_cancel, alg_chi_zero]
  have h := covector_eigen_of_hasSenDerivAt p H1 _ _ hD c ((0 : ℤ) : ℂ_[p])
    (fun v d hv => senDeriv_cyclotomic_eigen_sum_key_atEveryPrime p hp H1 H2 hH2 _ c 0 (Or.inl rfl) hc' v d hv) j
  simp [subIntScalarMatrix, mul_sub, Finset.sum_sub_distrib] at h
  linear_combination h

theorem alg_wt_of_atEveryPrime (hR : ReductionProperty p) : WeightVectorIsEigenvectorAtEveryPrime p := by
  intro hp X a T hT f hf H k hH hW
  obtain ⟨I, _, _, H1, ν, B, d, hD, rfl⟩ := hf
  obtain ⟨m, ν', B', L, hD', hν, -, hs⟩ := hR X I a H1 ν B hD
  set d' : Fin m → ℂ_[p] := fun l => ∑ i, d i * padicIntToComplexPadic p (L i l) with hd'
  have hco : co p d ν = co p d' ν' := by
    funext y
    simp only [co, hν y, map_sum, padicIntToComplexPadic_mul, Finset.mul_sum, hd', Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hco] at hW ⊢
  have hH2 := alg_open_inf p hH hD'.1
  have hc : ∀ σ ∈ H ⊓ H1, ∀ j, ∑ i, d' i * repMatrixComplexPadic p B' σ i j =
      cyclotomicCharPow p σ k * σ • d' j := by
    intro σ hσ
    have hσ' := Subgroup.mem_inf.1 hσ
    have he := alg_span_zero p ν' hs
      (fun j => ∑ i, d' i * repMatrixComplexPadic p B' σ i j - cyclotomicCharPow p σ k * σ • d' j) ?_
    · exact fun j => sub_eq_zero.1 (he j)
    intro y
    have h1 := hW σ hσ'.1 y
    simp only [co, hD'.2.2 σ hσ'.2 y, map_sum, padicIntToComplexPadic_mul, inertia_smul_sum_mul_fintype,
      AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂.inertia_smul_padicIntToComplexPadic] at h1
    rw [← sub_eq_zero] at h1
    rw [← h1]
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, repMatrixComplexPadic, mul_assoc]
    rw [Finset.sum_comm]
  obtain ⟨Θ, hΘ, hTΘ⟩ := exists_senDerivMatrix_of_datum_atEveryPrime p hp hT hD'
  have hrow := weight_covector_eigen_senDerivMatrix_atEveryPrime p hp H1 (H ⊓ H1) hD'.1 hH2 B' hD'.2.1 Θ hΘ d' k hc
  rw [hTΘ]
  funext y
  simp only [co, hrow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.Coboundary
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightVectorSpan.CovectorKernel

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_sub_mul_log_cyclotomic_eq_coboundary_atEveryPrime (hp : 2 ≤ p) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (g l : padicInertiaSubgroup p → ℤ_[p])
    (hg : ∀ σ ∈ H, ∀ τ ∈ H, g (σ * τ) = g σ + g τ) (hl : ∀ σ ∈ H, ∀ τ ∈ H, l (σ * τ) = l σ + l τ)
    (hgc : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H → (p : ℤ_[p]) ^ k ∣ g σ)
    (hlc : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H → (p : ℤ_[p]) ^ k ∣ l σ)
    (hlog : ∀ σ ∈ H, padicIntToComplexPadic p (l σ) = padicLogSeries p (padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ))) :
    ∃ (H' : Subgroup (padicInertiaSubgroup p)) (w v : ℂ_[p]), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H ∧
      ∀ σ ∈ H', padicIntToComplexPadic p (g σ) - w * padicLogSeries p (padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ)) = σ • v - v := by
  have hB := B_rep H g l hg hl hgc hlc
  have hB2 := B2_rep H l hl hlc
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative_atEveryPrime p (Fin 3) H (unipotentRepThree g l) hp hH hB
  obtain ⟨Θ2, hΘ2⟩ := continuousRep_has_derivative_atEveryPrime p (Fin 2) H (unipotentRepTwo l) hp hH hB2
  have h20 : Θ 2 0 = 1 := (senDeriv_unipotentRepThree_eq_two H hH g l Θ hΘ Θ2 hΘ2).trans (senDeriv_unipotentRepTwo_log_eq_one H hH l hlog Θ2 hΘ2)
  have hc1 : ∀ i, Θ i 1 = 0 := col_fix H hH _ Θ hΘ 1 (fun σ _ i => by
    fin_cases i <;> simp [repMatrixComplexPadic, unipotentRepThree, AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra.padicIntToComplexPadic_zero, AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra.padicIntToComplexPadic_one])
  have hc2 : ∀ i, Θ i 2 = 0 := col_fix H hH _ Θ hΘ 2 (fun σ _ i => by
    fin_cases i <;> simp [repMatrixComplexPadic, unipotentRepThree, AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra.padicIntToComplexPadic_zero, AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra.padicIntToComplexPadic_one])
  set d : Fin 3 → ℂ_[p] := ![0, 1, -Θ 1 0] with hd
  have hdΘ : ∀ j, ∑ i, d i * Θ i j = ((0 : ℤ) : ℂ_[p]) * d j := by
    intro j
    fin_cases j <;> simp [hd, Fin.sum_univ_three, hc1, hc2, h20]
  obtain ⟨H', hH'o, hH'H, hK⟩ := AbsoluteGrothendieck.SenOperatorOnFunctions.WeightVectorSpan.left_eigenvector_eq_sum_weight_covectors_atEveryPrime p hp H (unipotentRepThree g l) Θ hH hB hΘ 0
  obtain ⟨m, c, t, hc, hdt⟩ := hK d hdΘ
  have hex : ∃ i, c i 1 ≠ 0 := by
    by_contra hne
    push Not at hne
    have h1 := congrFun hdt 1
    simp [hd, Finset.sum_apply, hne] at h1
  obtain ⟨i, hi⟩ := hex
  refine ⟨H', -(c i 2 / c i 1), c i 0 * (c i 1)⁻¹, hH'o, hH'H, fun σ hσ => ?_⟩
  have e0 := hc i σ hσ 0
  have e1 := hc i σ hσ 1
  simp [Fin.sum_univ_three, repMatrixComplexPadic, unipotentRepThree, AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra.alg_chi_zero, AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra.padicIntToComplexPadic_zero,
    AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra.padicIntToComplexPadic_one] at e0 e1
  have hinv : σ • (c i 1)⁻¹ = (c i 1)⁻¹ := by
    have h := inertia_smul_mul₇ σ (c i 1)⁻¹ (c i 1)
    rw [inv_mul_cancel₀ hi, inertia_smul_one₂, ← e1] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  rw [← hlog σ (hH'H hσ), inertia_smul_mul₇, hinv, ← e0]
  field_simp
  ring

end

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights

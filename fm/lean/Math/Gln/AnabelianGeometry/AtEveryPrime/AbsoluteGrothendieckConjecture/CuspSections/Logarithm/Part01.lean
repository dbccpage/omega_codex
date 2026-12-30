import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.Part01
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.TriangularDerivative


namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
  Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem log_one_atEveryPrime : FirstReductionStatementAtEveryPrime p := by
  intro H V _ _ _ _ _ _ ρ R b μ hBH hμ e he hinj hρe f hf hfr Θ ⟨H1, B, o1, le1, hact, _, hD⟩
  obtain ⟨H5, κ, o5, le51, le5H, hfe, hρa, hκ, hκc⟩ :=
    log_kappa p ρ hBH.2.1 hBH.2.2.2.2 e he hinj hρe f hf hfr H1 o1
  obtain ⟨Θ', hD'⟩ := continuousRep_has_derivative_atEveryPrime p (Fin 3) H5 _ hBH.1 o5 (isContinuousPadicRep_affineQuadraticRep p hκ hκc)
  obtain ⟨u', hu0, hu'⟩ := log_ker p Θ' (log_senDerivMatrix_affineQuadraticRep_triangular_atEveryPrime p hBH.1 o5 hκ hκc Θ' hD')
  have hA : ∀ σ ∈ H5, ∀ n : ℕ,
      infiniteMatrixMulVec p (repMatrixComplexPadic p B σ) (mu0 p μ 2 (e (Multiplicative.ofAdd 1) ^ n)) =
      log_P p (mu0 p μ 2 (e (Multiplicative.ofAdd 1)) - truncOne)
        (padicIntToComplexPadic p (κ σ) + padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ) * (n : ℂ_[p])) := by
    intro σ hσ n
    have hσH : σ ∈ H := le5H hσ
    rw [log_app_mu p ρ f (fun _ => 1) B ⟨σ, hσH⟩ (hact ⟨σ, hσH⟩ (le51 hσ)), ← map_pow,
      ← ofAdd_nsmul, hρa ⟨σ, hσH⟩ hσ, hfe ⟨σ, hσH⟩ hσ, inv_one, mul_one, ← map_mul, ← ofAdd_add,
      log_exp p hμ (by norm_num) e he]
    congr 1
    simp only [nsmul_eq_mul, mul_one, map_add, map_mul, map_natCast]
  have hL : ∀ σ ∈ H5, ∀ j i, ∑ i', padicIntToComplexPadic p (log_L p μ (e (Multiplicative.ofAdd 1)) j i') *
      repMatrixComplexPadic p (affineQuadraticRep p κ) σ i' i =
      ∑ j', repMatrixComplexPadic p B σ j j' * padicIntToComplexPadic p (log_L p μ (e (Multiplicative.ofAdd 1)) j' i) := by
    intro σ hσ j i
    obtain ⟨a0, a1, a2⟩ := log_c_act p hμ (e (Multiplicative.ofAdd 1)) (repMatrixComplexPadic p B σ) _ _ (hA σ hσ)
    have a0 := congrFun a0 j
    have a1 := congrFun a1 j
    have a2 := congrFun a2 j
    rw [app_eq] at a0 a1 a2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, log_c] at a0 a1 a2
    fin_cases i
    · refine Eq.trans ?_ a0.symm
      simp [Fin.sum_univ_three, repMatrixComplexPadic, affineQuadraticRep]
      ring
    · refine Eq.trans ?_ a1.symm
      simp [Fin.sum_univ_three, repMatrixComplexPadic, affineQuadraticRep, map_ofNat]
      ring
    · refine Eq.trans ?_ a2.symm
      simp [Fin.sum_univ_three, repMatrixComplexPadic, affineQuadraticRep]
      ring
  have hN := AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_main p (Fin 3) (W0 R 2) H5 H5 H1 _ _ Θ' Θ
    (log_L p μ (e (Multiplicative.ofAdd 1))) o5 le_rfl le51 hL hD' hD
  obtain ⟨c0, c1, c2⟩ := log_c_nil p hμ (e (Multiplicative.ofAdd 1))
  simp only [log_c] at c0 c1 c2
  refine ⟨fun j => ∑ i, padicIntToComplexPadic p (log_L p μ (e (Multiplicative.ofAdd 1)) j i) * u' i, ?_, ?_,
    Submodule.mem_top⟩
  · show ∑ i, padicIntToComplexPadic p (log_L p μ (e (Multiplicative.ofAdd 1)) emptyWord i) * u' i = 1
    rw [Fin.sum_univ_three, c0, c1, c2, hu0]
    norm_num
  · funext j
    rw [app_eq]
    calc ∑ j', Θ j j' * ∑ i, padicIntToComplexPadic p (log_L p μ (e (Multiplicative.ofAdd 1)) j' i) * u' i
        = ∑ i, (∑ j', Θ j j' * padicIntToComplexPadic p (log_L p μ (e (Multiplicative.ofAdd 1)) j' i)) * u' i := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j' _ => by ring
      _ = ∑ i, (∑ i', padicIntToComplexPadic p (log_L p μ (e (Multiplicative.ofAdd 1)) j i') * Θ' i' i) * u' i := by
          simp only [hN]
      _ = ∑ i', padicIntToComplexPadic p (log_L p μ (e (Multiplicative.ofAdd 1)) j i') * infiniteMatrixMulVec p Θ' u' i' := by
          simp only [app_eq, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j' _ => by ring
      _ = 0 := by simp [hu']

end

end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂

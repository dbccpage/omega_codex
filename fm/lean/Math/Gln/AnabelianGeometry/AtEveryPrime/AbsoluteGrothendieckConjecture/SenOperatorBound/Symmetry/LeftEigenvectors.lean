import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.LeftEigenvectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs


namespace AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂ AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem covectorEigenform_holds_atEveryPrime : CovectorEigenformAtEveryPrime p := by
  intro I _ _ H H' B Θ s k hp2 hHo hle hD hs j'
  obtain ⟨Θ1, hD1⟩ := continuousRep_has_derivative_atEveryPrime p (Fin 1) H' (log_B1 p) hp2 hHo (log_B1_rep p)
  have h0 : infiniteMatrixMulVec p Θ1 (fun _ => (1 : ℂ_[p])) = ((0 : ℕ) : ℂ_[p]) • fun _ => (1 : ℂ_[p]) :=
    log_eig p H' H' (log_B1 p) Θ1 hD1 hHo le_rfl _ (fun σ _ => smul_one σ) 0 (fun σ _ => by
      funext i; fin_cases i
      simp only [infiniteMatrixMulVec, repMatrixComplexPadic, log_B1, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      show padicIntToComplexPadic p ((1 : Matrix (Fin 1) (Fin 1) ℤ_[p]) 0 0) * 1 = _
      simp)
  have hT1 : Θ1 0 0 = 0 := by
    have := congrFun h0 0
    simpa [infiniteMatrixMulVec, tsum_fintype] using this
  have key : ∀ u w, hasSenDerivAt p H (repMatrixComplexPadic p B) u w →
      ∑ i, s i * w i = (k : ℂ_[p]) * ∑ i, s i * u i := by
    intro u w hd
    have h1 := hD1.1 _ _ (tendsto_cofinite_zero_of_finite p _) (left_key p H H' B s k hHo hs u w hd)
    have h2 := congrFun h1 0
    simp only [infiniteMatrixMulVec, tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at h2
    have h3 : (0 : Fin 1) = default := rfl
    rw [← h3, hT1, zero_mul] at h2
    exact sub_eq_zero.1 h2
  set c : I → ℂ_[p] := fun j => ∑ i, s i * Θ i j - (k : ℂ_[p]) * s j with hc
  have hu : ∀ u, tendstoZeroCofinite p u → (∃ w, hasSenDerivAt p H (repMatrixComplexPadic p B) u w) → ∑ j, c j * u j = 0 := by
    rintro u hu0 ⟨w, hw⟩
    have e := key u w hw
    rw [hD.1 u w hu0 hw] at e
    simp only [infiniteMatrixMulVec, tsum_fintype, Finset.mul_sum] at e
    rw [Finset.sum_comm] at e
    simp only [hc, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [sub_eq_zero]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_) (e.trans ?_)
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  set Z : Set (I → ℂ_[p]) := {v | ∑ j, c j * v j = 0}
  have hZ : IsClosed Z := isClosed_eq
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)) continuous_const
  set v0 : I → ℂ_[p] := fun j => if j = j' then 1 else 0
  have hv0 : v0 ∈ closure Z := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨n, a, u, hul, hlt⟩ := hD.2 v0 (tendsto_cofinite_zero_of_finite p _) ε hε
    refine ⟨∑ l, a l • u l, ?_, ?_⟩
    · show ∑ j, c j * (∑ l, a l • u l) j = 0
      have e : ∑ j, c j * (∑ l, a l • u l) j = ∑ l, a l * ∑ j, c j * u l j := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      exact Finset.sum_eq_zero fun l _ => by rw [hu (u l) (hul l).1 (hul l).2, mul_zero]
    · rw [dist_eq_norm, ← vnorm_eq]; exact hlt
  have := hZ.closure_eq ▸ hv0
  simp only [Z, v0, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, hc] at this
  exact sub_eq_zero.1 this

end

end AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors

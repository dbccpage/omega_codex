import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.Main

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (N : Matrix (Fin h) (Fin h) ℂ_[p])

def matrixLogSeries₂ (i : Fin h) : padicComplexPowerSeries p h := ∑ j, C (N i j) * logOneAddX₂ p j

theorem eulerDerivation_eq_sum_Q_pderiv (f : padicComplexPowerSeries p h) : LogarithmicVectorField p N f = ∑ i, (1 + X i) * matrixLogSeries₂ N i * pderiv (R := ℂ_[p]) i f := rfl

theorem eulerDerivation_add (f g : padicComplexPowerSeries p h) : LogarithmicVectorField p N (f + g) = LogarithmicVectorField p N f + LogarithmicVectorField p N g := by
  simp only [eulerDerivation_eq_sum_Q_pderiv, map_add, mul_add, Finset.sum_add_distrib]

theorem eulerDerivation_sub (f g : padicComplexPowerSeries p h) : LogarithmicVectorField p N (f - g) = LogarithmicVectorField p N f - LogarithmicVectorField p N g := by
  simp only [eulerDerivation_eq_sum_Q_pderiv, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem eulerDerivation_mul (f g : padicComplexPowerSeries p h) : LogarithmicVectorField p N (f * g) = LogarithmicVectorField p N f * g + f * LogarithmicVectorField p N g := by
  rw [eulerDerivation_eq_sum_Q_pderiv, eulerDerivation_eq_sum_Q_pderiv, eulerDerivation_eq_sum_Q_pderiv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem eulerDerivation_C₂ (a : ℂ_[p]) : LogarithmicVectorField p N (C a) = 0 := by
  simp only [eulerDerivation_eq_sum_Q_pderiv, pderiv_C, mul_zero, Finset.sum_const_zero]

theorem eulerDerivation_one : LogarithmicVectorField p N 1 = 0 := by simpa using eulerDerivation_C₂ N 1

theorem eulerDerivation_zero : LogarithmicVectorField p N 0 = 0 := by simpa using eulerDerivation_C₂ N 0

theorem eulerDerivation_C_mul (a : ℂ_[p]) (f : padicComplexPowerSeries p h) : LogarithmicVectorField p N (C a * f) = C a * LogarithmicVectorField p N f := by
  rw [eulerDerivation_mul, eulerDerivation_C₂, zero_mul, zero_add]

theorem eulerDerivation_sum₂ {ι : Type*} (s : Finset ι) (f : ι → padicComplexPowerSeries p h) :
    LogarithmicVectorField p N (∑ i ∈ s, f i) = ∑ i ∈ s, LogarithmicVectorField p N (f i) :=
  map_sum (AddMonoidHom.mk' (LogarithmicVectorField p N) (eulerDerivation_add N)) f s

theorem eulerDerivation_log (k : Fin h) : LogarithmicVectorField p N (logOneAddX₂ p k) = matrixLogSeries₂ N k := by
  rw [eulerDerivation_eq_sum_Q_pderiv, Finset.sum_eq_single k]
  · rw [mul_comm (1 + X k), mul_assoc, one_add_X_mul_pderiv_log_self, mul_one]
  · intro i _ hik
    rw [pderiv_log_one_add_X_of_ne k i hik, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

theorem eulerDerivation_Q (A : Matrix (Fin h) (Fin h) ℂ_[p]) (k : Fin h) : LogarithmicVectorField p N (matrixLogSeries₂ A k) = matrixLogSeries₂ (A * N) k := by
  rw [matrixLogSeries₂, eulerDerivation_sum₂]
  simp only [eulerDerivation_C_mul, eulerDerivation_log]
  exact sum_C_mul_sum_C_mul A N _ k

theorem matrixLogSeries_mem_tateAlgebra {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (i : Fin h) : matrixLogSeries₂ N i ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
  sum_mem fun j _ => mul_mem (isRestricted_C _ _) (log_one_add_X_mem_tateAlgebra j hr0 hr1)

theorem coeff_single_matrixLogSeries (k j : Fin h) : coeff (Finsupp.single j 1) (matrixLogSeries₂ N k) = N k j := by
  classical
  rw [matrixLogSeries₂, map_sum]
  simp [coeff_C_mul, coeff_single_log_one_add_X]

theorem eulerDerivation_mem_tateAlgebra {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    LogarithmicVectorField p N f ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
  sum_mem fun i _ => mul_mem (mul_mem (one_add_X_mem_tateAlgebra r i) (matrixLogSeries_mem_tateAlgebra N hr0.le hr1 i))
    (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.isRestricted_powerSeriesPartialDeriv (fun _ => hr0) i hf)

theorem exists_gaussNorm_eulerDerivation_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : ∃ Cd : ℝ, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h r,
    polyradiusGaussNorm (fun _ : Fin h => r) (LogarithmicVectorField p N f) ≤ Cd * polyradiusGaussNorm (fun _ : Fin h => r) f := by
  have hrh : ∀ _ : Fin h, (0 : ℝ) < r := fun _ => hr0
  have hI0 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateAlgebraProperties_thm ℂ_[p] h
  have hnorm := hI0.1 (fun _ => r) hrh
  have hmul := hI0.2.1 (fun _ => r) hrh
  have hA : ∀ i, (1 + X i) * matrixLogSeries₂ N i ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun i =>
    mul_mem (one_add_X_mem_tateAlgebra r i) (matrixLogSeries_mem_tateAlgebra N hr0.le hr1 i)
  refine ⟨∑ i, polyradiusGaussNorm (fun _ : Fin h => r) ((1 + X i) * matrixLogSeries₂ N i) / r, fun f hf => ?_⟩
  have hd : ∀ i, pderiv (R := ℂ_[p]) i f ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun i => AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.isRestricted_powerSeriesPartialDeriv hrh i hf
  rw [eulerDerivation_eq_sum_Q_pderiv]
  refine (polyradiusGaussNorm_sum_le hr0 _ _ (fun i => mul_mem (hA i) (hd i))).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hmul _ (hA i) _ (hd i)]
  have h1 := (hnorm.1 _ (hA i)).1
  have h2 : polyradiusGaussNorm (fun _ : Fin h => r) (pderiv (R := ℂ_[p]) i f) ≤
      polyradiusGaussNorm (fun _ : Fin h => r) f / r := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_powerSeriesPartialDeriv_le hrh i hf
  calc polyradiusGaussNorm (fun _ => r) ((1 + X i) * matrixLogSeries₂ N i) * polyradiusGaussNorm (fun _ => r) (pderiv (R := ℂ_[p]) i f)
      ≤ polyradiusGaussNorm (fun _ => r) ((1 + X i) * matrixLogSeries₂ N i) * (polyradiusGaussNorm (fun _ => r) f / r) :=
        mul_le_mul_of_nonneg_left h2 h1
    _ = _ := by ring

def latticeMapMatrix {h' : ℕ} (π : Fin h → Fin h' → ℤ_[p]) : Matrix (Fin h) (Fin h') ℂ_[p] :=
  Matrix.of fun i k => (rankOneBaseCp p).ι (π i k)

theorem pushforward_matrixLogSeries {h' : ℕ} (σ : padicAbsGaloisGroup p) (π : Fin h → Fin h' → ℤ_[p]) (i : Fin h) :
    ps_R σ π (matrixLogSeries₂ N i) = ∑ k, C ((N.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) * latticeMapMatrix π) i k) *
      logOneAddX₂ p k := by
  simp only [matrixLogSeries₂, map_sum, map_mul, ps_R_C, ps_log]
  exact ps_sum_C (N.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ)) (latticeMapMatrix π) _ i

theorem pshC_E {h' : ℕ} (N' : Matrix (Fin h') (Fin h') ℂ_[p]) (σ : padicAbsGaloisGroup p) (π : Fin h → Fin h' → ℤ_[p])
    (hN : N.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) * latticeMapMatrix π = latticeMapMatrix π * N') (f : padicComplexPowerSeries p h) :
    twistedSubstitutionCp p σ π (LogarithmicVectorField p N f) = LogarithmicVectorField p N' (twistedSubstitutionCp p σ π f) := by
  rw [ps_R_eq, ps_R_eq]
  have key : ∀ i, ps_R σ π (matrixLogSeries₂ N i) = ∑ k, C ((rankOneBaseCp p).ι (π i k)) * matrixLogSeries₂ N' k := fun i => by
    rw [pushforward_matrixLogSeries, hN]
    exact (ps_sum_C (latticeMapMatrix π) N' _ i).symm
  have hT : ∀ i, ps_R σ π ((1 + X i) * matrixLogSeries₂ N i * pderiv (R := ℂ_[p]) i f) = ∑ k, (1 + X k) * matrixLogSeries₂ N' k *
        (ps_R σ π (pderiv (R := ℂ_[p]) i f) * pderiv (R := ℂ_[p]) k (ps_phi π i)) := by
    intro i
    rw [map_mul, map_mul, key, map_add, map_one, ps_R_X]
    have e1 : ∀ k, (1 + X k) * matrixLogSeries₂ N' k * (ps_R σ π (pderiv (R := ℂ_[p]) i f) * pderiv (R := ℂ_[p]) k (ps_phi π i)) =
        matrixLogSeries₂ N' k * ps_R σ π (pderiv (R := ℂ_[p]) i f) * ((1 + X k) * pderiv (R := ℂ_[p]) k (ps_phi π i)) := fun k => by ring
    simp_rw [e1, ps_th_phi]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [eulerDerivation_eq_sum_Q_pderiv]
  rw [map_sum, Finset.sum_congr rfl fun i _ => hT i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ps_chain]
  exact (Finset.mul_sum _ _ _).symm

end
end AbsoluteGrothendieck.OpenSubgroupModule.Sen

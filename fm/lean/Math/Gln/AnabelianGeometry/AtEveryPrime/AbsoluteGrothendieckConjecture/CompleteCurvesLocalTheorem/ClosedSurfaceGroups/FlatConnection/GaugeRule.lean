import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.GaugeRule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.ThetaOnMatrices

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e R m q n : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
  {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}

theorem gauge_rule_mod_weight_one_atEveryPrime (hD : TransportRankOne.PowerSeriesDivisionStepAtEveryPrime p) (hp : 2 ≤ p) (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u)
    (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G) (Ub : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (E Θ : Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e))) (W : Matrix (Fin R) (Fin q) (padicComplexPowerSeries p (d + 1 + e)))
    (L : Matrix (Fin n) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (cc : Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (F' : Matrix (Fin q) (Fin m) (padicComplexPowerSeries p (d + 1 + e))) (g : padicComplexPowerSeries p (d + 1 + e))
    (Cc : Fin (d + 1) → Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (Cc' : Fin e → Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (b : Fin (d + 1) → Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (b' : Fin e → Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (a : Fin (d + 1) → Matrix (Fin n) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (a' : Fin e → Matrix (Fin n) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (hUB : ∀ i j, Ub i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) (hEB : ∀ i j, E i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) (hLB : ∀ i j, L i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _)
    (hcB : ∀ i j, cc i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) (hgB : g ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) (hC : ∀ k i j, Cc k i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _)
    (hC' : ∀ k i j, Cc' k i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) (hb : ∀ k i j, b k i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _)
    (hb' : ∀ k i j, b' k i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) (ha : ∀ k i j, a k i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _)
    (ha' : ∀ k i j, a' k i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _)
    (h1 : g • Θ = E * (∑ j, t j • Cc j + ∑ l, u l • Cc' l) + W * F' + (∑ j, t j • b j + ∑ l, u l • b' l))
    (h2 : L * Θ = ∑ j, t j • a j + ∑ l, u l • a' l) (h3 : L * (Ub * W.map (inertiaActionPowerSeriesHom act σ)) = 0)
    (h4 : g • (L * (Ub * Θ.map (inertiaActionPowerSeriesHom act σ))) = L * Θ * cc + L * E * cc.map (senDerivation₂ p d e c t) -
      senDerivation₂ p d e c t g • (L * (Ub * E.map (inertiaActionPowerSeriesHom act σ)))) (j : Fin (d + 1)) :
    g • (C (chi p (σ : padicAbsGaloisGroup p)) : padicComplexPowerSeries p (d + 1 + e)) • (L * (Ub * E.map (inertiaActionPowerSeriesHom act σ)) * (Cc j).map (inertiaActionPowerSeriesHom act σ) +
      L * (Ub * (b j).map (inertiaActionPowerSeriesHom act σ))) = inertiaActionPowerSeriesHom act σ g • (a j * cc + L * E * cc.map (auxiliaryDerivationDatum p (c j)) -
        auxiliaryDerivationDatum p (c j) g • (L * (Ub * E.map (inertiaActionPowerSeriesHom act σ)))) := by
  have h5 : inertiaActionPowerSeriesHom act σ g • Θ.map (inertiaActionPowerSeriesHom act σ) = E.map (inertiaActionPowerSeriesHom act σ) * (∑ j, t j • Cc j + ∑ l, u l • Cc' l).map
      (inertiaActionPowerSeriesHom act σ) + W.map (inertiaActionPowerSeriesHom act σ) * F'.map (inertiaActionPowerSeriesHom act σ) + (∑ j, t j • b j + ∑ l, u l • b' l).map (inertiaActionPowerSeriesHom act σ) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), ← Matrix.map_add _ (map_add _), ← h1]
    exact Matrix.ext fun _ _ => (map_mul _ _ _).symm
  rw [map_inertia_sum_smul hHT hL σ hσ, map_inertia_sum_smul hHT hL σ hσ] at h5
  rw [h2, matrix_map_E_eq_sum_smul_map_dth, sz_E_eq] at h4
  have hs : ∀ {f}, f ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ → inertiaActionPowerSeriesHom act σ f ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ := fun hf => bounded_twisted_substitution _ _ hf
  have hX := matrix_mul_apply_mem hLB (matrix_mul_apply_mem hUB (N := E.map (inertiaActionPowerSeriesHom act σ)) fun _ _ => hs (hEB _ _))
  rw [← sub_eq_zero]
  refine eq_zero_of_sum_smul_add_sum_smul_eq_zero₂_atEveryPrime hD hp hHT hL (fun j => g • (C (chi p (σ : padicAbsGaloisGroup p)) : padicComplexPowerSeries p (d + 1 + e)) •
    (L * (Ub * E.map (inertiaActionPowerSeriesHom act σ)) * (Cc j).map (inertiaActionPowerSeriesHom act σ) + L * (Ub * (b j).map (inertiaActionPowerSeriesHom act σ))) -
    inertiaActionPowerSeriesHom act σ g • (a j * cc + L * E * cc.map (auxiliaryDerivationDatum p (c j)) - auxiliaryDerivationDatum p (c j) g • (L * (Ub * E.map (inertiaActionPowerSeriesHom act σ)))))
    (fun l => g • (L * (Ub * E.map (inertiaActionPowerSeriesHom act σ)) * (Cc' l).map (inertiaActionPowerSeriesHom act σ) + L * (Ub * (b' l).map (inertiaActionPowerSeriesHom act σ))) -
      inertiaActionPowerSeriesHom act σ g • (a' l * cc)) (fun k i i' => ?_) (fun k i i' => ?_) ?_ j
  · exact sub_mem (mul_mem hgB (mul_mem (bounded_C₂ _) (add_mem (matrix_mul_apply_mem hX (fun _ _ => hs (hC k _ _)) i i')
      (matrix_mul_apply_mem hLB (matrix_mul_apply_mem hUB fun _ _ => hs (hb k _ _)) i i')))) (mul_mem (hs hgB) (sub_mem (add_mem
      (matrix_mul_apply_mem (ha k) hcB i i') (matrix_mul_apply_mem (matrix_mul_apply_mem hLB hEB) (fun _ _ => dth_mem_B_of_mem_atEveryPrime hD hp _ (hcB _ _)) i i'))
      (mul_mem (dth_mem_B_of_mem_atEveryPrime hD hp _ hgB) (hX i i'))))
  · exact sub_mem (mul_mem hgB (add_mem (matrix_mul_apply_mem hX (fun _ _ => hs (hC' k _ _)) i i')
      (matrix_mul_apply_mem hLB (matrix_mul_apply_mem hUB fun _ _ => hs (hb' k _ _)) i i'))) (mul_mem (hs hgB) (matrix_mul_apply_mem (ha' k) hcB i i'))
  · exact gauge_identity_of_theta_expansion t _ u g _ _ Ub E _ _ _ L cc _ _ _ _ _ _ a a' h3 h4 h5

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl

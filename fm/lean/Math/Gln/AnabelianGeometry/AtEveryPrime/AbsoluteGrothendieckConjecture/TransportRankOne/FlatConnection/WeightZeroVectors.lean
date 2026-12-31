import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.WeightZeroVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.DivisionByCoordinates

namespace AbsoluteGrothendieck.TransportRankOne.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e R m : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
  {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}
attribute [local irreducible] evZ

theorem gauge_rule_coefficients_atEveryPrime (hD : PowerSeriesDivisionStepAtEveryPrime p) (hp : 2 ≤ p) (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u)
    (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G) (Ub : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (hU : Ub * T.map (semilinearSeriesAction₂ p act σ) = Ub.map (senDerivation₂ p d e c t) + T * Ub)
    (E : Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e))) (cc : Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (g : padicComplexPowerSeries p (d + 1 + e)) (a : Fin (d + 1) → Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (a' : Fin e → Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (hUB : ∀ i j, Ub i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) (hEB : ∀ i j, E i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) (hcB : ∀ i j, cc i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _)
    (hgB : g ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) (haB : ∀ k i j, a k i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) (haB' : ∀ k i j, a' k i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _)
    (hΘ : E.map (senDerivation₂ p d e c t) + T * E = ∑ j, t j • a j + ∑ l, u l • a' l)
    (hg : g • (Ub * E.map (inertiaActionPowerSeriesHom act σ)) = E * cc) (j : Fin (d + 1)) :
    auxiliaryDerivationDatum p (c j) g • (Ub * E.map (inertiaActionPowerSeriesHom act σ)) + (g * C (chi p (σ : padicAbsGaloisGroup p))) • (Ub * (a j).map (inertiaActionPowerSeriesHom act σ)) =
      a j * cc + E * cc.map (auxiliaryDerivationDatum p (c j)) := by
  obtain ⟨h1, h2⟩ := action_logarithmSolution_eq_cyclotomic hHT hL σ hσ
  simp only [actA_eq_inertiaActionPowerSeriesHom] at h1 h2
  have h1' : ∀ j, inertiaActionPowerSeriesHom act σ (t j) = C (chi p (σ : padicAbsGaloisGroup p)) * t j := h1
  have hT : T.map (semilinearSeriesAction₂ p act σ) = T.map (inertiaActionPowerSeriesHom act σ) := Matrix.ext fun _ _ => actA_eq_inertiaActionPowerSeriesHom _ _
  have h3 : ∑ j, t j • (E.map (inertiaActionPowerSeriesHom act σ)).map (auxiliaryDerivationDatum p (c j)) + T.map (inertiaActionPowerSeriesHom act σ) * E.map (inertiaActionPowerSeriesHom act σ) =
      ∑ j, (C (chi p (σ : padicAbsGaloisGroup p)) * t j) • (a j).map (inertiaActionPowerSeriesHom act σ) + ∑ l, u l • (a' l).map (inertiaActionPowerSeriesHom act σ) := by
    rw [matrix_map_E_eq_sum_smul_map_dth] at hΘ
    refine Matrix.ext fun i k => ?_
    have := congrArg (inertiaActionPowerSeriesHom act σ) (congrFun (congrFun hΘ i) k)
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      smul_eq_mul, map_add, map_sum, map_mul, h1', h2, dth_polydiscAction hHT σ hσ] at this ⊢
    rw [← this]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∀ j, g • (Ub * (E.map (inertiaActionPowerSeriesHom act σ)).map (auxiliaryDerivationDatum p (c j)) + Ub.map (auxiliaryDerivationDatum p (c j)) * E.map (inertiaActionPowerSeriesHom act σ)) +
      auxiliaryDerivationDatum p (c j) g • (Ub * E.map (inertiaActionPowerSeriesHom act σ)) = E * cc.map (auxiliaryDerivationDatum p (c j)) + E.map (auxiliaryDerivationDatum p (c j)) * cc := fun j => by
    rw [← matrix_map_dth_mul, ← matrix_map_dth_smul, hg, matrix_map_dth_mul]
  have h5 : ∑ j, t j • (auxiliaryDerivationDatum p (c j) g • (Ub * E.map (inertiaActionPowerSeriesHom act σ)) +
      (g * C (chi p (σ : padicAbsGaloisGroup p))) • (Ub * (a j).map (inertiaActionPowerSeriesHom act σ)) - (a j * cc + E * cc.map (auxiliaryDerivationDatum p (c j)))) +
      ∑ l, u l • (g • (Ub * (a' l).map (inertiaActionPowerSeriesHom act σ)) - a' l * cc) = 0 := by
    rw [hT, matrix_map_E_eq_sum_smul_map_dth] at hU
    rw [matrix_map_E_eq_sum_smul_map_dth] at hΘ
    exact gauge_identity_combination t u g _ _ Ub T _ E _ cc _ _ _ _ a _ a' _ h3 hΘ hU h4 hg
  have hs : ∀ {f}, f ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ → inertiaActionPowerSeriesHom act σ f ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ := fun hf => bounded_twisted_substitution _ _ hf
  rw [← sub_eq_zero]
  refine Matrix.ext fun i k => ?_
  refine eq_zero_of_sum_coordinates_mul_eq_zero_atEveryPrime hD hp hHT hL (fun j => (auxiliaryDerivationDatum p (c j) g • (Ub * E.map (inertiaActionPowerSeriesHom act σ)) +
      (g * C (chi p (σ : padicAbsGaloisGroup p))) • (Ub * (a j).map (inertiaActionPowerSeriesHom act σ)) - (a j * cc + E * cc.map (auxiliaryDerivationDatum p (c j))) :
        Matrix (Fin R) (Fin m) _) i k)
    (fun l => (g • (Ub * (a' l).map (inertiaActionPowerSeriesHom act σ)) - a' l * cc : Matrix (Fin R) (Fin m) _) i k) (fun j => ?_) (fun l => ?_) ?_ j
  · exact sub_mem (add_mem (mul_mem (dth_mem_B_of_mem_atEveryPrime hD hp _ hgB) (matrix_mul_apply_mem hUB (fun _ _ => hs (hEB _ _)) i k))
      (mul_mem (mul_mem hgB (bounded_C₂ _)) (matrix_mul_apply_mem hUB (fun _ _ => hs (haB j _ _)) i k)))
      (add_mem (matrix_mul_apply_mem (haB j) hcB i k) (matrix_mul_apply_mem hEB (fun _ _ => dth_mem_B_of_mem_atEveryPrime hD hp _ (hcB _ _)) i k))
  · exact sub_mem (mul_mem hgB (matrix_mul_apply_mem hUB (fun _ _ => hs (haB' l _ _)) i k)) (matrix_mul_apply_mem (haB' l) hcB i k)
  · have := congrFun (congrFun h5 i) k
    rwa [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply] at this

end

end AbsoluteGrothendieck.TransportRankOne.Fl

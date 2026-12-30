import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.StableWeightZeroVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.DivisionByCoordinates

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e R m q n : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
  {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}
attribute [local irreducible] evZ

theorem isThetaEigenOneAtTorsion_of_twisted_atEveryPrime (hS : TorsionTranslationRingHom p) (hJ : ClosedSurfaceClasses.UnconditionalSenOperator.SenOperatorOnJetEigenvectorsAtEveryPrime p) (hp : 2 ≤ p) {U Q}
    (hB : ClosedSurfaceClasses.IsFreeSenModuleWith p d e R act c up U T Q) (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {W : Fin q → Fin R → padicIntMvPowerSeries p (d + 1 + e)} {a} (hW : TwV p act c U H W a)
    (hL : isLogHodgeTateDecomposition p d e c up t u) : IsThetaEigenOneAtTorsion c t T W := by
  intro i
  have hB0 : ClosedSurfaceClasses.IsFreeSenModule p d e R act c up U T := by
    obtain ⟨h1, H0, H1, n1, c1, ⟨g1, g2, g3, g4, -⟩, h2⟩ := hB
    exact ⟨h1, H0, H1, n1, c1, ⟨g1, g2, g3, g4, trivial⟩, h2⟩
  obtain ⟨y, hy⟩ := hW
  obtain ⟨a0, h3⟩ := hJ hp d e act c up hB.1 H (y i) (a i) hH (fun σ hσ => (hy i σ hσ).2) t u hL
  have hY : ∀ k, invMatrixLogCoordinate c up k ∈ polydiscFunctionSubring p _ ∧ ∀ ζ, IsPrimePowerTorsionPoint p ζ → evZ p ζ (invMatrixLogCoordinate c up k) = 0 := fun k => by
    have := fun i => mul_mem (C_mem_polydiscFunctionSubring (linearFormMatrixInv c up k i)) (show _ ∈ polydiscFunctionSubring p _ from (hS _).2.2.1 i)
    refine ⟨sum_mem fun i _ => this i, fun ζ hζ => ?_⟩
    rw [invMatrixLogCoordinate, evZ_sum hS hζ _ this]
    exact Finset.sum_eq_zero fun i _ => by
      rw [evZ_mul hS hζ (C_mem_polydiscFunctionSubring _) ((hS _).2.2.1 i), evZ_log hS hζ, mul_zero]
  have ht := fun j => th_eq_logCoordinate_castAdd₂ hB.1 hL j ▸ hY (Fin.castAdd e j)
  have hu := fun j => u_eq_logCoordinate_natAdd₂ hB.1 hL j ▸ hY (Fin.natAdd (d + 1) j)
  have m1 := fun j => mul_mem (C_mem_polydiscFunctionSubring (a i j)) (ht j).1
  have m2 := fun j => mul_mem (C_mem_polydiscFunctionSubring (a0 j)) (hu j).1
  have s1 := sum_mem (t := Finset.univ) fun j _ => m1 j
  have s2 := sum_mem (t := Finset.univ) fun j _ => m2 j
  refine ⟨C ((1 : ℤ) : ℂ_[p]) + ∑ j, C (a i j) * t j + ∑ l, C (a0 l) * u l,
    add_mem (add_mem (C_mem_polydiscFunctionSubring _) s1) s2, fun ζ hζ => ?_, fun r => ?_⟩
  · rw [evZ_add hS hζ (add_mem (C_mem_polydiscFunctionSubring _) s1) s2, evZ_add hS hζ (C_mem_polydiscFunctionSubring _) s1, evZ_C₂ hS hζ,
      evZ_sum hS hζ _ m1, evZ_sum hS hζ _ m2, Finset.sum_eq_zero, Finset.sum_eq_zero]
    · simp
    · exact fun j _ => by rw [evZ_mul hS hζ (C_mem_polydiscFunctionSubring _) (hu j).1, (hu j).2 ζ hζ, mul_zero]
    · exact fun j _ => by rw [evZ_mul hS hζ (C_mem_polydiscFunctionSubring _) (ht j).1, (ht j).2 ζ hζ, mul_zero]
  · refine MvPowerSeries.ext fun I => h3 R U T hB0 H (fun r => iA p (W i r)) 1 (multiIndexTotalDegree I) hH
      (fun σ hσ r J _ => ?_) r I le_rfl
    have h5 : semilinearVectorAction₂ p act U σ (fun r => iA p (W i r)) r = padicIntSeriesInclusion p _ (auxiliaryActionDatum p act U σ (W i) r) := by
      simp only [semilinearVectorAction₂, actA_eq_inertiaActionPowerSeriesHom, polydiscAction_iA]
      symm
      exact (map_sum (padicIntSeriesInclusion p _) _ _).trans (Finset.sum_congr rfl fun k _ => map_mul (padicIntSeriesInclusion p _) _ _)
    rw [h5, (hy i σ hσ).1, Pi.smul_apply, smul_eq_mul, mul_assoc, map_mul, MvPowerSeries.map_C,
      MvPowerSeries.coeff_C_mul, map_mul, zpow_one]
    rfl

theorem exists_matrix_eq_sum_smul_add_sum_smul_atEveryPrime (hD : TransportRankOne.PowerSeriesDivisionStepAtEveryPrime p) (hp : 2 ≤ p) (hL : isLogHodgeTateDecomposition p d e c up t u)
    {F : Matrix (Fin n) (Fin m) (padicComplexPowerSeries p (d + 1 + e))} (hf : ∀ i j, HasGrowthOrderLeOne p (F i j))
    (h0 : ∀ ζ, IsPrimePowerTorsionPoint p ζ → F.map (evZ p ζ) = 0) :
    ∃ (a : Fin (d + 1) → Matrix (Fin n) (Fin m) _) (a' : Fin e → Matrix (Fin n) (Fin m) _),
      (∀ k i j, a k i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) ∧ (∀ k i j, a' k i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) ∧ F = ∑ j, t j • a j + ∑ l, u l • a' l := by
  choose a a' ha ha' h using fun i j => exists_eq_sum_coordinates_mul_bounded_atEveryPrime hD hp hL (hf i j) fun ζ hζ => congrFun (congrFun (h0 ζ hζ) i) j
  refine ⟨fun k i j => a i j k, fun k i j => a' i j k, fun k i j => ha i j k, fun k i j => ha' i j k,
    Matrix.ext fun i j => ?_⟩
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  exact h i j

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl

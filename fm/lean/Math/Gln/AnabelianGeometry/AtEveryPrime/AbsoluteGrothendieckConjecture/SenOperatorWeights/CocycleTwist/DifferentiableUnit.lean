import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.DifferentiableUnit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.ExponentialTwist
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.DifferentiableVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Basic

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sec
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.IwasawaAlgebraModules
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.W71.Sn (mvSeriesVanishesToOrder Z_actV Z_coeff_eq actV_sub mvSeriesVanishesToOrder_sub_jetPolynomial taylorCoeffAt_zero_eq_coeff mvSeriesVanishesToOrder_mul_left mvSeriesVanishesToOrder_sum formalSeriesExp)
open AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
open AbsoluteGrothendieck.L0 (form chi dZ)
open scoped MvPowerSeries.WithPiTopology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
open AbsoluteGrothendieck.W71.Sn (formalSeriesExp_add seriesAction_formalSeriesExp senJet_ex_const exists_formalSeriesExp_eq_one_add_mul Z_actA)

theorem sc_exists_b_atEveryPrime {H : Subgroup (padicInertiaSubgroup p)} {y : padicInertiaSubgroup p → Fin h → ℤ_[p]} (hL : IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act N)
    (hy : Coc p act H y) : ∃ b a : Fin h → ℂ_[p], hasCyclotomicDeriv (sc_b act y b) b a := by
  obtain ⟨T, hS⟩ := AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.exists_sen_matrix p h 1 _ N _ (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.lat_restrictToOpenSubgroup hL) (rankOne_module_of_cocycle_atEveryPrime hL hy)
  obtain ⟨u, hu, h0⟩ := sc_unit_atEveryPrime hS
  have h1 := hasCyclotomicDeriv_congr (a' := fun σ => MvPowerSeries.map (rankOneBaseCp p).ι (th p (y σ)) * semilinearSeriesAction₂ p act σ (u 0))
    hy.1 (fun σ hσ => by
      rw [res_actV hσ]
      simp [semilinearVectorAction₂, cocycleOverPadicComplex, Matrix.mulVec, dotProduct])
    (hasCyclotomicDeriv_map (LinearMap.proj (R := ℂ_[p]) (φ := fun _ : Fin 1 => padicComplexPowerSeries p h) 0) (continuous_apply 0) hu)
  simp only [LinearMap.proj_apply] at h1
  generalize u 0 = f at h0 h1
  generalize SenOperatorOnVectors p N T u 0 = g at h1
  let b : Fin h → ℂ_[p] := fun j => (coeff 0 f)⁻¹ • coeff (Finsupp.single j 1) f
  have hc0 : ∀ x : Fin h → ℂ_[p], coeff 0 (formalSeriesExp (lg p x)) = 1 := fun x => senJet_ex_const (constantCoeff_logForm x)
  have hZ : mvSeriesVanishesToOrder 1 (f - C (coeff 0 f) * formalSeriesExp (lg p b)) := fun I hI => by
    rw [map_sub, coeff_C_mul, sub_eq_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hI with h2 | h2
    · rw [AbsoluteGrothendieck.W71.Sn.multiIndexTotalDegree_eq_degree₅, Finsupp.degree_eq_zero_iff] at h2
      rw [h2, hc0, mul_one]
    · obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff I).1 h2
      rw [sc_ex_lin]
      exact (mul_inv_cancel_left₀ h0 _).symm
  have hG : ∀ σ I, multiIndexTotalDegree I ≤ 1 → coeff I (MvPowerSeries.map (rankOneBaseCp p).ι (th p (y σ)) * semilinearSeriesAction₂ p act σ f) =
      σ • coeff 0 f * coeff I (formalSeriesExp (lg p (sc_b act y b σ))) := fun σ I hI => by
    have h2 := mvSeriesVanishesToOrder_mul_left 1 (MvPowerSeries.map (rankOneBaseCp p).ι (th p (y σ))) _ (Z_actA 1 act σ _ hZ)
    rw [action_eq_powerSeriesActionRingHom, map_sub, map_mul, powerSeriesActionRingHom_C, ← action_eq_powerSeriesActionRingHom, ← action_eq_powerSeriesActionRingHom, mul_sub,
      mul_left_comm, sc_tw] at h2
    rw [Z_coeff_eq 1 h2 hI, coeff_C_mul]
  have hc := fun I => hasCyclotomicDeriv_map (coeff I) (WithPiTopology.continuous_coeff ℂ_[p] I) h1
  refine ⟨b, _, hasCyclotomicDeriv_pi fun j => hasCyclotomicDeriv_congr (K := ⊤) isOpen_univ (fun σ _ => ?_)
    (hasCyclotomicDeriv_smul (hasCyclotomicDeriv_inv h0 (hc 0)) (hc (Finsupp.single j 1)))⟩
  have h3 : σ • coeff 0 f ≠ 0 := (map_ne_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)).2 h0
  rw [hG σ 0 (by simp [multiIndexTotalDegree]), hG σ _ (by simp [multiIndexTotalDegree]), hc0, sc_ex_lin, mul_one, smul_eq_mul,
    inv_mul_cancel_left₀ h3]

end

end AbsoluteGrothendieck.OpenSubgroupModule.Sec

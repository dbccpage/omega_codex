import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.NormalizedDeterminant
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.WeightZeroCharacter
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.CuspCoordinates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.CharacterStabilizer
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.WeightsAtCusps

namespace AbsoluteGrothendieck.DeterminantFactorization.De
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem polynomialFamilyDeterminant_of_rules_atEveryPrime (hGR : GroupElementLinearTermRules p) (hPU : GroupRingSubstitutionRules p) (hPC : SubstitutionJointContinuity p) (hEV : GroupRingEvaluationRulesAtEveryPrime p) (hSW : SenWeightRulesAtEveryPrime p)
    (hWa : HomWeightExistsUniqueAtEveryPrime p) : DeterminantStatementAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hyp hZ d b hb
  have hp : 2 ≤ p := hyp.1.1
  obtain ⟨δ, hδ, hδb, hδl⟩ := exists_dual_basis_isHom_top hb
  refine ⟨?_, fun a U xv hFox hC => ?_⟩
  · obtain ⟨a, U, hMod, h2, h3⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix.exists_isSemilinearModuleData_fox_matrices H0 F ρ hyp.1.2.1 hyp.1.2.2.1 hyp.1.2.2.2.2.1 ⊤ H0 d b
      isOpen_univ hyp.1.2.1 le_rfl (fun σ _ u => ⟨fun _ => Subgroup.mem_top _, fun _ => Subgroup.mem_top _⟩) hb
    refine ⟨a, U, fun c i => δ i (x c), ⟨hMod, fun σ l hl i => ?_, fun σ ψ hψ φ hφ j => h3 σ σ.2 ψ hψ φ hφ j⟩,
      fun l hl c => hδl l hl (x c)⟩
    exact h2 σ σ.2 (fun v => l v)
      ⟨(continuous_and_map_mul_of_isHom_top hl).1.comp continuous_subtype_val, fun y y' => (continuous_and_map_mul_of_isHom_top hl).2 _ _⟩ i
  have hMod := hFox.1
  obtain ⟨w, φ, hφ1, hφW⟩ := sum_cusp_values_eq_sum_weights_sub_atEveryPrime ρ hyp hZ
  have hcoc := normalizedDeterminant_cocycle w hPU hMod
  have hcont := normalizedDet_cont w hPC hMod
  set c := normalizedDet w U with hc
  have hsen : ∀ ξ : Fin d → ℂ_[p], Tor p ξ →
      HasSenWeight p (fun σ => padicLogSeries p (ev p ξ (c σ))) (cuspWeightSum p xv φ ξ) ∧ ∃ k : ℤ, cuspWeightSum p xv φ ξ = k := by
    rintro ξ ⟨m, hm⟩
    have hm' : ∀ i, ξ i ^ p ^ (m + 1) = 1 := fun i => by rw [pow_succ, pow_mul, hm i, one_pow]
    obtain ⟨ψ, hψ, hψb, hψz⟩ := exists_pPowerOrderChar_basis_values δ hδ hδb (m + 1) (Nat.succ_pos m) ξ hm'
    obtain ⟨r, ks, hW⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix.exists_hasCohomologyWeights₂_atEveryPrime p H0 F ρ hyp.1 ⊤ isOpen_univ ψ hψ (exists_open_preservesSubgroupChar_atEveryPrime ρ hyp ψ hψ)
    have hξ : ξ = fun k => (ψ (b k) : ℂ_[p]) := funext fun k => (hψb k).symm
    have hsum : cuspWeightSum p xv φ ξ = ((∑ i, ks i - w : ℤ) : ℂ_[p]) := by
      rw [← hφW ψ r ks hψ hW]
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 1
      rw [((hEV d).2.2 (m + 1) ξ hm').2.1 (xv e), hψz (x e)]
      simp only [coord_dual hδ hδb hC]
    refine ⟨?_, _, hsum⟩
    rw [hsum]
    obtain ⟨H', hH'o, -, l, hl0, hl⟩ := exists_det_ev_mul_eq_cyclotomicCharPow_mul_smul ρ hb hFox ψ hψ hW
    refine (hSW hp).2.2.2.2.2.2.2 (fun σ => ev p ξ (c σ)) _ l H' hH'o hl0 fun σ hσ => ?_
    rw [hc, c_ev_atEveryPrime w hEV ξ (m + 1) hm' σ, mul_assoc, hξ, hl σ hσ, ← mul_assoc]
    congr 1
    simp only [cyclotomicCharPow, padicIntToComplexPadic]
    rw [← map_mul, ← Units.val_mul, ← _root_.zpow_add, neg_add_eq_sub]
  have hS0 : HasSenWeight p (fun σ => padicLogSeries p (padicIntToComplexPadic p (constantCoeff (c σ)))) 0 := by
    have h1 := (hsen 1 ⟨0, fun i => by simp⟩).1
    have hs1 : cuspWeightSum p xv φ 1 = 0 := by
      unfold cuspWeightSum
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [(hEV d).1, ((hGR d).2.2.1 (xv e)).1, show padicIntToComplexPadic p 1 = 1 from map_one _, hφ1]
    rw [hs1] at h1
    simpa only [(hEV d).1] using h1
  have hu1 : constantCoeff (c 1) = 1 := by rw [hc, normalizedDet_one w hMod, map_one]
  have humul : ∀ σ ∈ H0, ∀ τ ∈ H0,
      constantCoeff (c (σ * τ)) = constantCoeff (c σ) * constantCoeff (c τ) := by
    intro σ hσ τ hτ
    rw [hcoc σ hσ τ hτ, map_mul, ((hPU.2 d d (a σ)).2.2.2 (c τ)).1]
  have hucont : ContinuousOn (fun σ => constantCoeff (c σ)) H0 := by
    have := hcont 0
    simpa only [coeff_zero_eq_constantCoeff_apply] using this
  obtain ⟨H, hHo, hHH0, hHu⟩ := exists_open_subgroup_eq_one_of_senWeight_zero_atEveryPrime hp hSW hWa hMod.1 hucont humul hu1 hS0
  have hcus := cusps_of_isFoxMatrixOfAction_atEveryPrime ρ hyp hb hFox hC
  refine ⟨H, w, c, φ, hHH0, fun σ _ => det_eq_C_cyclotomicChar_pow_mul_normalizedDet w σ, ⟨⟨hHo, semilinearModuleData_actionMatrix_one hMod,
    fun σ hσ τ hτ => hMod.2.1 σ (hHH0 hσ) τ (hHH0 hτ), fun i j => (semilinearModuleData_continuousOn_actionMatrix hMod i j).mono hHH0⟩,
    ⟨hcus.1, fun σ hσ e => hcus.2 σ (hHH0 hσ) e⟩,
    ⟨fun I => (hcont I).mono hHH0, hHu, fun σ hσ τ hτ => hcoc σ (hHH0 hσ) τ (hHH0 hτ)⟩, hφ1,
    fun ξ hξ => (hsen ξ hξ).1, fun ξ hξ => (hsen ξ hξ).2⟩, fun ψ r ks hψ hW => hφW ψ r ks hψ hW⟩

end

end AbsoluteGrothendieck.DeterminantFactorization.De

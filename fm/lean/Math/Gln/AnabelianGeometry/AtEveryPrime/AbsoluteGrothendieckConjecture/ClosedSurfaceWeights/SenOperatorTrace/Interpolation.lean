import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.SenOperatorTrace.Interpolation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.SenOperatorTrace.TraceOnFreeCover
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.SenOperatorTrace.FirstMomentDescent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.SenOperatorTrace.HaarDistribution
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.SenOperatorTrace.ZerothMoment

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem gt_interpT_atEveryPrime (hLef : LefschetzTraceEqTwo p) : gt_InterpT_Cut_atEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e hL Q₁ Ha hQ₁ hHa V d gt hVo hF
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    have := hG.1
    omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  obtain ⟨H, hHo, hHH0, hK, -⟩ := hG.2.2.2.2.2 V hVo
  have hKt : actionPreservesSubgroup p ρt H (V.comap pr) := fun σ hσ u => by
    simp only [Subgroup.mem_comap]
    rw [hL.2.2.2.2.2.2.2.1 σ u]
    exact hK σ hσ (pr u)
  have hVto : IsOpen ((V.comap pr : Subgroup Ph) : Set Ph) := hVo.preimage hL.2.2.1
  obtain ⟨a, U, hMod, hA3a, hA3U⟩ :=
    exists_isSemilinearModuleData_fox_matrices (p := p) H0 Ph ρt hG.2.1 hL.1 hL.2.2.2.2.2.2.1 (V.comap pr) H d gt hVto hHo hHH0 hKt hF
  obtain ⟨-, C, hTh⟩ := existsBoundedActionDerivative_holds_atEveryPrime p hp3 H a U hMod
  obtain ⟨Q₀, hQ₀⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments.momentDistributionExists_of_senOperator_atEveryPrime p (AbsoluteGrothendieck.SenOperatorClosedSurface.Final.surfaceSenOperatorExists_holds_atEveryPrime p) H0 F ρ hG 0
  set D : ℤ := (Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F)) : ℤ) - 2 with hDdef
  set κ : ℤ := (d : ℤ) - 1 - (V.index : ℤ) * D with hκdef
  refine ⟨max C 0, fun n => ?_⟩
  obtain ⟨Th, hIsMat, hnorm, hDer⟩ := hTh n
  set c := sharpRootEpsilonSubOneAtEveryPrime p (by omega) n
  set T := senMatrixSeries p c Th
  have hT : ∀ i k, T i k ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p n) (T i k) ≤ (p : ℝ) ^ ((n : ℝ) + max C 0) := fun i k => by
    obtain ⟨h1, h2⟩ := senMatrix_mem_tateAlgebra_gaussNorm_le_atEveryPrime p hp3 n Th hIsMat i k
    refine ⟨h1, h2.trans (hnorm.trans ?_)⟩
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [le_max_left C 0])
  have hr : 0 < torsionPointRadius p n := torsionRadius_pos n
  set B : ℝ := (p : ℝ) ^ ((n : ℝ) + max C 0) with hBdef
  have hB1 : 1 ≤ B := Real.one_le_rpow hp1 (by positivity)
  have hB0 : 0 ≤ B := by linarith
  have htr := AbsoluteGrothendieck.SenOperatorFreeProP.BB.gauss_tr_pow_rpow p hr T n (max C 0) hT 1 le_rfl
  have htr' : Matrix.trace (T ^ 1) ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p n) (Matrix.trace (T ^ 1)) ≤ B := by
    refine ⟨htr.1, htr.2.trans (le_of_eq ?_)⟩
    rw [hBdef]
    congr 1
    push_cast
    ring
  have hone : (1 : MvPowerSeries (Fin d) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p n) (1 : MvPowerSeries (Fin d) ℂ_[p]) ≤ B :=
    ⟨Subring.one_mem _, (AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.uniformRadius_gaussNorm_one_le _).trans hB1⟩
  have hk := gauss_zsmul p hr 1 hB0 hone (-κ)
  rw [zsmul_one] at hk
  have hsum := sum_mem_and_polyradiusGaussNorm_sum_le p hr Finset.univ
    ![(((-κ : ℤ)) : MvPowerSeries (Fin d) ℂ_[p]), Matrix.trace (T ^ 1)] hB0 (fun i _ => by
      fin_cases i
      · exact hk
      · exact htr')
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsum
  refine ⟨_, hsum.1, hsum.2, fun ψL ψ' hψL hψn hψ' => ?_⟩
  set z : Fin d → ℂ_[p] := fun k => ψL (pr (gt k : Ph)) - 1 with hzdef
  have hz : ∀ k, ‖z k‖ ≤ torsionPointRadius p n := fun k => by
    refine torsion_norm_le_levelRadius_of_one_add_pow_eq_one p n (z k) ?_
    rw [hzdef]
    simp only [add_sub_cancel]
    exact hψn _ (gt k).2
  set Tz : Matrix (Fin d) (Fin d) ℂ_[p] := Matrix.of (senMatrixAt p c z Th) with hTzdef
  have hev : evalCpPowerSeries p z ((((-κ : ℤ)) : MvPowerSeries (Fin d) ℂ_[p]) + Matrix.trace (T ^ 1)) =
      Matrix.trace Tz - (κ : ℂ_[p]) := by
    have hevx0 : ∀ x : tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n),
        evalCpPowerSeries p z (x : MvPowerSeries (Fin d) ℂ_[p]) = tateAlgebraEvalHom p hz x := fun x => rfl
    have h1 : (((-κ : ℤ)) : MvPowerSeries (Fin d) ℂ_[p]) + Matrix.trace (T ^ 1) =
        ((((((-κ : ℤ)) : tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n)) +
          (⟨Matrix.trace (T ^ 1), htr.1⟩ : tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n))) :
            tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n)) : MvPowerSeries (Fin d) ℂ_[p]) := by
      simp only [Subring.coe_add, Subring.coe_intCast]
    rw [h1]
    rw [hevx0]
    have hevx : ∀ x : tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n),
        tateAlgebraEvalHom p hz x = evalCpPowerSeries p z (x : MvPowerSeries (Fin d) ℂ_[p]) := fun x => rfl
    rw [map_add, map_intCast, sub_eq_neg_add, ← Int.cast_neg, hevx]
    congr 1
    have h2 := AbsoluteGrothendieck.SenOperatorFreeProP.BB.ev_tr_pow p hz T (fun i k => (hT i k).1) 1
    have hTz : Matrix.of (fun a b => evalCpPowerSeries p z (T a b)) = Tz := rfl
    exact h2.trans (by rw [pow_one, hTz])
  rw [hev]
  have hχ : IsPPowerOrderChar p V (characterToUnitsHom V ψL hψL) := characterToUnitsHom_isChar hψL n hψn
  obtain ⟨m, ks, hW, hcz⟩ := exists_hasCohomologyWeights_senMatrix_trace_atEveryPrime p H0 F ρ hG Ph g gen pr ρt e V d gt H a U n Th
    ⟨hL, hVo, hF, hHo, hHH0, hKt, hMod, hA3a, hA3U, hIsMat, hDer⟩ (characterToUnitsHom V ψL hψL)
    (characterToUnitsHom_lc hψL) (characterToUnitsHom_pow hψL n hψn)
  have hψ'c : IsChr p V ψ' := inv_isChr hψL ψ' hψ'
  have hID1 := gt_id_any_atEveryPrime p H0 F ρ hG 1 Q₁ hQ₁ V hVo (characterToUnitsHom V ψL hψL) hχ ψ' hψ'c
    (apply_eq_characterToUnitsHom_inv hψL ψ' hψ') m ks hW
  have hID0 := gt_id_any_atEveryPrime p H0 F ρ hG 0 Q₀ hQ₀ V hVo (characterToUnitsHom V ψL hψL) hχ ψ' hψ'c
    (apply_eq_characterToUnitsHom_inv hψL ψ' hψ') m ks hW
  have hQ0c := index_mul_zerothMoment_character_atEveryPrime p hLef ρ hG Q₀ Ha hQ₀ hHa V hVo ψ' hψ'c
  have hHc := gt_haar_chr p Ha hHa V hVo ψ' hψ'c
  simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hID0
  simp only [pow_one] at hID1
  have htriv : (∀ x ∈ V, ψ' x = 1) ↔ (∀ v, characterToUnitsHom V ψL hψL v = 1) := by
    constructor
    · intro h v
      apply Units.ext
      rw [characterToUnitsHom_val, Units.val_one]
      have h1 := h v v.2
      rw [hψ'] at h1
      have h2 := hψL.2.2 _ v.2 _ (V.inv_mem v.2)
      rw [mul_inv_cancel, hψL.2.1, h1, mul_one] at h2
      exact h2.symm
    · intro h x hx
      rw [hψ']
      have h1 : ψL x = 1 := by
        have := congrArg Units.val (h ⟨x, hx⟩)
        rwa [characterToUnitsHom_val, Units.val_one] at this
      have h2 := hψL.2.2 _ hx _ (V.inv_mem hx)
      rw [mul_inv_cancel, hψL.2.1, h1, one_mul] at h2
      exact h2.symm
  have hcz' : Matrix.trace Tz = ∑ i, ((ks i : ℤ) : ℂ_[p]) +
      ((d : ℂ_[p]) - ((m : ℂ_[p]) + if ∀ v, characterToUnitsHom V ψL hψL v = 1 then 0 else 1)) := hcz
  rw [hcz', LinearMap.sub_apply, mul_sub, hID1, hHc]
  rw [hID0] at hQ0c
  rw [hκdef, hDdef]
  push_cast
  by_cases h1 : ∀ v, characterToUnitsHom V ψL hψL v = 1
  · have h1' := htriv.2 h1
    rw [if_pos h1, if_pos h1']
    rw [if_pos h1'] at hQ0c
    linear_combination (-1 : ℂ_[p]) * hQ0c
  · have h1' : ¬ ∀ x ∈ V, ψ' x = 1 := fun h => h1 (htriv.1 h)
    rw [if_neg h1, if_neg h1']
    rw [if_neg h1'] at hQ0c
    linear_combination (-1 : ℂ_[p]) * hQ0c

theorem galois_senOperatorTraceEqOne_of_lefschetz_atEveryPrime (hLef : LefschetzTraceEqTwo p) : GaloisSenOperatorTraceEqOneAtEveryPrime p :=
  galois_senOperatorTraceEqOne_of_interpolation_atEveryPrime p (gt_haar_atEveryPrime p hLef) (gt_interpT_atEveryPrime p hLef)

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace

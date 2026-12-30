import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.SenMatrixBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Interpolation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Interpolation.GaussNormTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.WeightIdentity.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.SenMatrix.TracePowerSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.SenMatrix.WeightsExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.SenMatrix.FoxMatrices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.SenMatrix.Characters

namespace AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Filter Topology Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem interp_of_id (hID : AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity.ID_Cut p) : AbsoluteGrothendieck.SenOperatorFreeProP.BB.Interp_Cut p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hG j Q hj hQ V d g hVo hF
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    have := hG.1
    omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  obtain ⟨H, hHo, hHH0, hK, -⟩ := hG.2.2.2.2.2 V hVo
  obtain ⟨a, U, hMod, hA3a, hA3U⟩ :=
    exists_isSemilinearModuleData_fox_matrices H0 F ρ hG.2.1 hG.2.2.1 hG.2.2.2.2.1 V H d g hVo hHo hHH0 hK hF
  obtain ⟨-, C, hTh⟩ := existsBoundedActionDerivative_holds p hp3 H a U hMod
  have hAct : Continuous fun q : H0 × F => ρ q.1 q.2 := hG.2.2.2.2.1
  have hcoord := fun l : Fin d => ((free_basis_exists_homs p F V d g hVo hF).2.1
    (fun i => if i = l then (1 : ℤ_[p]) else 0)).exists
  choose f hf hfg using hcoord
  refine ⟨(j : ℝ) * max C 0, fun n => ?_⟩
  obtain ⟨Th, hIsMat, hnorm, hDer⟩ := hTh n
  set c := sharpRootEpsilonSubOne p (by omega) n
  set T := senMatrixSeries p c Th
  have hT : ∀ i k, T i k ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p n) (T i k) ≤ (p : ℝ) ^ ((n : ℝ) + max C 0) := fun i k => by
    obtain ⟨h1, h2⟩ := senMatrix_mem_tateAlgebra_gaussNorm_le p hp3 n Th hIsMat i k
    refine ⟨h1, h2.trans (hnorm.trans ?_)⟩
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [le_max_left C 0])
  obtain ⟨hfT, hfG⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.BB.gauss_tr_pow_rpow p (torsionRadius_pos n) T n (max C 0) hT j hj
  refine ⟨Matrix.trace (T ^ j), hfT, hfG, fun ψL ψ' hψL hψn hψ' => ?_⟩
  set ψ : PPowerTorsionChars p V n := ⟨characterToUnitsHom V ψL hψL, characterToUnitsHom_lc hψL, characterToUnitsHom_pow hψL n hψn⟩ with hψdef
  set z : Fin d → ℂ_[p] := fun k => (ψ.1 (g k) : ℂ_[p]) - 1 with hzdef
  have hzn : ∀ k, (1 + z k) ^ (p ^ n) = 1 := fun k => by
    have := congrArg Units.val (ψ.2.2 (g k))
    simpa [hzdef] using this
  have hz : ∀ k, ‖z k‖ ≤ torsionPointRadius p n := fun k => torsion_norm_le_levelRadius_of_one_add_pow_eq_one p n (z k) (hzn k)
  obtain ⟨ha1, hac⟩ := mod_cong p hMod n
  set Hz := torsionPointFixingSubgroup p H a n ha1 hMod.2.1
  have hHzH : Hz ≤ H := torsionPointFixingSubgroup_le p H a n ha1 hMod.2.1
  have hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p)) := torsionPointFixingSubgroup_open p hHo n ha1 hMod.2.1 hac
  have hHzF : ∀ σ ∈ Hz, isTrivialModPow p a n σ := torsionPointFixingSubgroup_fixes p H a n ha1 hMod.2.1
  have hKz : actionPreservesSubgroup p ρ Hz V := fun σ hσ => hK σ (hHzH hσ)
  have hkeep : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ Hz → ∀ v : V, ∀ h : ρ σ (v : F) ∈ V,
      (ψ.1 ⟨ρ σ (v : F), h⟩ : ℂ_[p]) = (σ : padicInertiaSubgroup p) • (ψ.1 v : ℂ_[p]) := by
    intro σ hσ v h
    have hcσ : Continuous fun u : F => ρ σ u :=
      hAct.comp (continuous_const.prodMk continuous_id)
    rw [char_action_eq_of_matrixCongrOneModPow p ρ hF n ψ σ (hK σ (hHzH hσ)) hcσ f hf hfg (a σ)
      (fun l i => hA3a σ (hHzH hσ) (f l) (hf l) i) (hHzF _ hσ).2 v h]
    refine (smul_root_eq_of_dvd_cyclotomicChar_sub_one p ?_ (σ : padicInertiaSubgroup p) (hHzF _ hσ).1).symm
    have := congrArg Units.val (ψ.2.2 v)
    simpa using this
  have hIsChar : IsPPowerOrderChar p V ψ.1 := ⟨ψ.2.1, n, ψ.2.2⟩
  have hDz := (senMatrix_at_torsion_point p hp3 H Hz a U n z Th hMod hzn hHzo hHzH hHzF hIsMat hDer).1
  have hrows := vecMul_fibreMatrix_rows ρ V g ψ.1 ψ.2.1 n ψ.2.2 Hz (hHzH.trans hHH0) hKz U
    (fun σ hσ => hA3U σ (hHzH hσ) ψ.1 hIsChar) (fun σ hσ => (hHzF σ hσ).1) hkeep
  have hq : ∀ (e' : ℕ) (ks : Fin e' → ℤ), HasCohomologyWeights p ρ V ψ.1 e' ks →
      Matrix.trace (Matrix.of (senMatrixAt p c z Th) ^ j) = ∑ i, ((ks i : ℤ) : ℂ_[p]) ^ j := by
    intro e' ks hW
    refine trace_pow_eq_sum_weights_pow ρ V d g hVo hF ψ.1 hIsChar _ (fun φ hφ k H' hH'o hH'H0 htw => ?_)
      ?_ e' ks hW j hj
    · obtain ⟨cc, hcc⟩ := hrows.2 φ k H' hφ htw
      have hH2 : IsOpen ((Hz ⊓ H' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
        rw [Subgroup.coe_inf]
        exact hHzo.inter hH'o
      obtain ⟨-, b, hb⟩ := vecMul_derivative_of_weight_row p hp3 hHzo hDz _ _ k hH2 cc hrows.1 hcc
      exact ⟨b, hb⟩
    · have hH2 : IsOpen ((Hz ⊓ Hz : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
        rw [Subgroup.coe_inf]
        exact hHzo.inter hHzo
      exact (vecMul_derivative_of_weight_row p hp3 hHzo hDz (fun j => (ψ.1 (g j) : ℂ_[p]) - 1)
        (fun j => (ψ.1 (g j) : ℂ_[p]) - 1) 0 hH2 (fun _ => 0) hrows.1 (fun σ hσ => by
          rw [(hrows.1 σ hσ.1).1]
          funext j
          simp [chiPow_zero, (hrows.1 σ hσ.1).2 j])).1
  have hev : evalCpPowerSeries p z (Matrix.trace (T ^ j)) =
      Matrix.trace (Matrix.of (senMatrixAt p c z Th) ^ j) :=
    AbsoluteGrothendieck.SenOperatorFreeProP.BB.ev_tr_pow p hz T (fun i k => (hT i k).1) j
  obtain ⟨e', ks, hW⟩ := exists_hasCohomologyWeights₂ p H0 F ρ hG V hVo ψ.1 hIsChar
    ⟨Hz, hHzo, hHzH.trans hHH0, hKz, hkeep⟩
  have hz' : (fun k => ψL ((g k : V) : F) - 1) = z := rfl
  rw [hz', hev, hq e' ks hW]
  exact (hID H0 F ρ hG j Q hj hQ V hVo ψ.1 hIsChar ψ' (inv_isChr hψL ψ' hψ')
    (apply_eq_characterToUnitsHom_inv hψL ψ' hψ') e' ks hW).symm

theorem interp_main (hID : AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity.ID_Cut p) : AbsoluteGrothendieck.SenOperatorFreeProP.BB.Interp_Cut p :=
  interp_of_id p hID

end

end AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix

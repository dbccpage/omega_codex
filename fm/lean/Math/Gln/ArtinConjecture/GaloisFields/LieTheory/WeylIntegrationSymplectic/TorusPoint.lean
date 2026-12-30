import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.DenominatorNorm
import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.ConstantClassFunction
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.PowerSums
import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments

open Matrix ArtinGalois.AW

variable {n : ℕ}

lemma norm_ee_eq_one (t : ℝ) : ‖ee t‖ = 1 := by
  rw [ee, Complex.norm_exp]; simp

def dg (θ : Fin n → ℝ) : grp n False := ArtinGalois.PW.mkG n False (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (fun i => ee (θ i))))

lemma tSp_eq (x : Fin n → ℂ) : ArtinGalois.BaseChangeLemmaOfInputs.tSp x = ArtinGaloisProofs.g1true.dfun x := rfl

lemma torusPoint_val_eq_diagonal (θ : Fin n → ℝ) : (dg θ).val.val = diagonal (ArtinGaloisProofs.g1true.dfun fun i => ee (θ i)) := by
  obtain ⟨hU, hG⟩ := ArtinGaloisProofs.g1true.diagonal_dfun_mem_grp False not_false (fun i => ee (θ i)) (fun j => norm_ee_eq_one _)
  rw [dg, tSp_eq]; exact ArtinGaloisProofs.g1true.mkG_val False _ hU hG

lemma qn_dg_eq_ev_Qm (θ : Fin n → ℝ) (m : ℕ) : qn (dg θ) m = ev θ (SymmetrizedPowerSum (m : ℤ)) := by
  rw [qn, torusPoint_val_eq_diagonal, diagonal_pow, trace_P]
  have h1 : ∀ j : Fin (2 * n + 1), ∑ k, ProjectionOffZeroEntry n j k * diagonal ((ArtinGaloisProofs.g1true.dfun fun i => ee (θ i)) ^ m) j k =
      if j.val = 0 then 0 else (ArtinGaloisProofs.g1true.dfun fun i => ee (θ i)) j ^ m := by
    intro j; rw [sum_P_left]; simp [diagonal_apply_eq]
  simp only [h1]
  have h2 := ArtinGaloisProofs.g1true.sum_dfun_pow (fun i => ee (θ i)) m
  rw [Fin.sum_univ_succ] at h2
  rw [Fin.sum_univ_succ, if_pos (by simp), zero_add]
  rw [Finset.sum_congr rfl fun i _ => if_neg (by rw [Fin.val_succ]; omega)]
  have h0 : (ArtinGaloisProofs.g1true.dfun fun i => ee (θ i)) 0 = 1 := by simp [ArtinGaloisProofs.g1true.dfun]
  rw [h0, one_pow] at h2
  have h3 := add_left_cancel h2
  rw [h3, SymmetrizedPowerSum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cc, map_add, ev_variablePow_eq_zpow, ev_variablePow_eq_zpow, inv_pow, _root_.zpow_neg, zpow_natCast]

lemma qn_dg_natAbs_eq_ev_Qm (θ : Fin n → ℝ) (z : ℤ) : qn (dg θ) (Int.natAbs z) = ev θ (SymmetrizedPowerSum z) := by
  rw [qn_dg_eq_ev_Qm]
  rcases Int.natAbs_eq z with h | h
  · rw [← h]
  · conv_rhs => rw [h, Qm_neg_eq]

lemma altC_zero_eq_ev_symplecticWeylDenominator (θ : Fin n → ℝ) : ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorSp 0 (fun i => ee (θ i)) = ev θ (SymplecticWeylDenominator : Lr n) := by
  rw [ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorSp, SymplecticWeylDenominator, AlgHom.map_det]
  congr 1
  ext r j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, evaluation_property, Pi.zero_apply, zero_add]

end ArtinGaloisProofs.SymplecticWeylMoments

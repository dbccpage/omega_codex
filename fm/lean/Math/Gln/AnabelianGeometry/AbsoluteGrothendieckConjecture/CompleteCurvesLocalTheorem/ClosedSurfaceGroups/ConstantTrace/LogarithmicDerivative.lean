import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.WeightZeroVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.TorsionPointVanishing

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dth_trace₂ {h R : ℕ} (φ : padicRationalSpace p h →+ ℂ_[p]) (M : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) :
    auxiliaryDerivationDatum p φ M.trace = (M.map (auxiliaryDerivationDatum p φ)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, dth_map_sum, Matrix.map_apply]

theorem map_dth_inverse {h R : ℕ} (φ : padicRationalSpace p h →+ ℂ_[p]) {U V : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)} (hUV : U * V = 1) :
    V.map (auxiliaryDerivationDatum p φ) = -(V * U.map (auxiliaryDerivationDatum p φ) * V) := by
  have h1 : (1 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)).map (auxiliaryDerivationDatum p φ) = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.one_apply]
    split_ifs
    · simpa using dth_C_eq_zero φ 1
    · simpa using dth_C_eq_zero φ 0
  have h2 := matrix_map_dth_mul φ V U
  rw [mul_eq_one_comm.1 hUV, h1] at h2
  have h3 := congrArg (· * V) h2
  simp only [add_mul, Matrix.mul_assoc _ U V, hUV, mul_one, zero_mul] at h3
  exact eq_neg_of_add_eq_zero_right h3.symm

theorem dth_trace_logDeriv_symm {h R : ℕ} (φ ψ : padicRationalSpace p h →+ ℂ_[p]) {U V : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)} (hUV : U * V = 1) :
    auxiliaryDerivationDatum p ψ (V * U.map (auxiliaryDerivationDatum p φ)).trace = auxiliaryDerivationDatum p φ (V * U.map (auxiliaryDerivationDatum p ψ)).trace := by
  rw [dth_trace₂, dth_trace₂, matrix_map_dth_mul, matrix_map_dth_mul, matrix_map_dth_comm φ ψ U, map_dth_inverse _ hUV, map_dth_inverse _ hUV, Matrix.trace_add,
    Matrix.trace_add, neg_mul, neg_mul, Matrix.trace_neg, Matrix.trace_neg, Matrix.mul_assoc _ V,
    Matrix.mul_assoc _ V, Matrix.trace_mul_comm (V * U.map (auxiliaryDerivationDatum p ψ))]

theorem dth_log_coordinate_eq_C {h : ℕ} (φ : padicRationalSpace p h →+ ℂ_[p]) (i : Fin h) :
    auxiliaryDerivationDatum p φ (logOneAddX₂ p i) = C (φ (Pi.single i 1)) := by
  rw [auxiliaryDerivationDatum, Finset.sum_eq_single i]
  · exact (congrArg _ (AbsoluteGrothendieck.SenOperatorDepthTwo.Core.invariantDerivation_logOneAddX_self p i)).trans (mul_one _)
  · exact fun m _ hm => (congrArg _ (AbsoluteGrothendieck.SenOperatorDepthTwo.Core.invariantDerivation_logOneAddX_of_ne p hm)).trans (mul_zero _)
  · exact fun h => absurd (Finset.mem_univ i) h

variable {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
  {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}

theorem dth_logCoordinate_eq_ite (hHT : openActionHodgeTateData p d e act c up) (k : Fin (d + 1)) (m : Fin (d + 1 + e)) :
    auxiliaryDerivationDatum p (c k) (invMatrixLogCoordinate c up m) = if m = Fin.castAdd e k then 1 else 0 := by
  have h1 := congrFun (congrFun (linearFormMatrixInv_mul_linearFormMatrix hHT) m) (Fin.castAdd e k)
  rw [Matrix.mul_apply, Matrix.one_apply] at h1
  simp only [linearFormMatrix_left] at h1
  simp only [invMatrixLogCoordinate, dth_map_sum, dth_mul_leibniz, dth_C_eq_zero, mul_zero, add_zero, dth_log_coordinate_eq_C, ← map_mul, ← map_sum, h1]
  split_ifs <;> simp

theorem dth_t_coordinate_eq_ite (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u) (k j : Fin (d + 1)) :
    auxiliaryDerivationDatum p (c k) (t j) = if j = k then 1 else 0 := by
  rw [th_eq_logCoordinate_castAdd₂ hHT hL, dth_logCoordinate_eq_ite hHT]
  simp only [(Fin.castAdd_injective _ _).eq_iff]

theorem dth_u_coordinate_eq_zero (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u) (k : Fin (d + 1)) (l : Fin e) :
    auxiliaryDerivationDatum p (c k) (u l) = 0 := by
  rw [u_eq_logCoordinate_natAdd₂ hHT hL, dth_logCoordinate_eq_ite hHT, if_neg]
  intro h
  have := congrArg Fin.val h
  have := k.2
  simp only [Fin.val_natAdd, Fin.val_castAdd] at *
  omega

theorem tr_ev_t (hS : TorsionTranslationRingHom p) (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u)
    {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (j : Fin (d + 1)) : t j ∈ polydiscFunctionSubring p _ ∧ evZ p ζ (t j) = 0 := by
  rw [th_eq_logCoordinate_castAdd₂ hHT hL, invMatrixLogCoordinate]
  have := fun i => mul_mem (C_mem_polydiscFunctionSubring (linearFormMatrixInv c up (Fin.castAdd e j) i)) (show _ ∈ polydiscFunctionSubring p _ from (hS _).2.2.1 i)
  refine ⟨sum_mem fun i _ => this i, ?_⟩
  rw [evZ_sum hS hζ _ this]
  exact Finset.sum_eq_zero fun i _ => by
    rw [evZ_mul hS hζ (C_mem_polydiscFunctionSubring _) ((hS _).2.2.1 i), evZ_log hS hζ, mul_zero]

theorem tr_s_tr {R : ℕ} (s : padicComplexPowerSeries p (d + 1 + e) →+* padicComplexPowerSeries p (d + 1 + e))
    {U V T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} (hUV : U * V = 1)
    (hU : U * T.map s = U.map (senDerivation₂ p d e c t) + T * U) :
    s T.trace = T.trace + ∑ j, t j * (V * U.map (auxiliaryDerivationDatum p (c j))).trace := by
  have hVU : V * U = 1 := mul_eq_one_comm.1 hUV
  have h1 : T.map s = V * (U.map (senDerivation₂ p d e c t) + T * U) := by rw [← hU, ← Matrix.mul_assoc, hVU, one_mul]
  have h2 : s T.trace = (T.map s).trace := by simp only [Matrix.trace, Matrix.diag_apply, map_sum, Matrix.map_apply]
  rw [h2, h1, mul_add, Matrix.trace_add, Matrix.trace_mul_comm V (T * U), Matrix.mul_assoc, hUV, mul_one, add_comm _ T.trace,
    matrix_map_E_eq_sum_smul_map_dth, Finset.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Tr

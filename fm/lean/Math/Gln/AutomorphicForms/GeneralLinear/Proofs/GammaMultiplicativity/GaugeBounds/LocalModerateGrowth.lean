import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FinitePlaceLemmas
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient

open NumberField IsDedekindDomain RamanujanSelberg Complex
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.LocalModerateGrowth

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → GodementJacquet.St_ht → EisensteinSums.FourierCoefficientSlowlyIncreasing → LocalWhittakerFactorModerateGrowth := by
  intro _ hcmp hht hcoM k _ _ _ v n r c Φ w κ hMG hFk hκ
  obtain ⟨y₀, hy₀⟩ : ∃ y, κ y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hκ (funext h)
  obtain ⟨-, C, hC⟩ := (hcoM k n r c Φ 0 hMG).1
  have H := hht k n
  have hj := (hcmp k n).jF v
  set y₁ := y₀ * finitePlaceEmbedding v (gv v y₀)⁻¹ with hy₁
  have hg1 : gv v y₁ = 1 := by
    rw [hy₁, map_mul, (hj _).2.1, mul_inv_cancel]
  have hk1 : ∀ g, κ (y₁ * finitePlaceEmbedding v g) = κ y₀ := fun g => by rw [hFk.2, hy₁, hFk.2]
  have hC0 : 0 ≤ C := by
    have h1 := hC 1
    have h2 : 0 < hh (1 : G k n) ^ r := pow_pos (lt_of_lt_of_le one_pos (H.one 1).1) _
    by_contra hneg
    push_neg at hneg
    have : C * hh (1 : G k n) ^ r < 0 := mul_neg_of_neg_of_pos hneg h2
    linarith [norm_nonneg (co c 0 Φ 1)]
  refine ⟨C * (hh y₁ * 3) ^ r / ‖κ y₀‖, r, fun g => ?_⟩
  have e := hFk.1 (y₁ * finitePlaceEmbedding v g)
  rw [map_mul, hg1, one_mul, (hj g).2.1, hk1] at e
  have hn : 0 < ‖κ y₀‖ := norm_pos_iff.mpr hy₀
  have hw : ‖w g‖ = ‖co c 0 Φ (y₁ * finitePlaceEmbedding v g)‖ / ‖κ y₀‖ := by
    rw [e, norm_mul, mul_div_cancel_right₀ _ hn.ne']
  rw [hw, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hn.le
  have h1 : hh (y₁ * finitePlaceEmbedding v g) ≤ hh y₁ * 3 * localMatrixSize v g := by
    have a := (H.one y₁).2.2.2 (finitePlaceEmbedding v g)
    have b := H.jF v g
    have p : 0 ≤ hh y₁ := le_trans zero_le_one (H.one y₁).1
    calc hh (y₁ * finitePlaceEmbedding v g) ≤ hh y₁ * hh (finitePlaceEmbedding v g) := a
      _ ≤ hh y₁ * (3 * localMatrixSize v g) := by gcongr
      _ = hh y₁ * 3 * localMatrixSize v g := by ring
  have p0 : 0 ≤ hh (y₁ * finitePlaceEmbedding v g) := le_trans zero_le_one (H.one _).1
  calc ‖co c 0 Φ (y₁ * finitePlaceEmbedding v g)‖ ≤ C * hh (y₁ * finitePlaceEmbedding v g) ^ r := hC _
    _ ≤ C * (hh y₁ * 3 * localMatrixSize v g) ^ r := by gcongr
    _ = C * (hh y₁ * 3) ^ r * localMatrixSize v g ^ r := by rw [mul_pow]; ring

end GeneralLinearForms.Proofs₂.LocalModerateGrowth

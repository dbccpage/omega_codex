import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.HaarInversion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionSelfAdjointBand
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem mem_fullRank_subgroup (γ : GL (Fin m) k) : IsUnipotentFromRow m γ := fun a _ h _ => absurd a.isLt (not_lt.2 h)

theorem moderate_mul_rapidDecay_bounded_on_band (hht : St_ht) {r : ℕ} {F H : G k m → ℂ} (hF : HasModerateGrowthOfOrder r F) (hqF : IsInvariantRationalUnipotentFromRow m F) (hH : IsRapidlyDecreasingOnBands H)
    {K : Set (G k m)} (hK : IsCompact K) (a b : ℝ) :
    ∃ C, ∀ g, lnd g ∈ Set.Icc a b → ∀ y ∈ K, ‖F (g * y)‖ * ‖H g‖ ≤ C := by
  have ha := hht k m
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ha.cont.continuousOn
  obtain ⟨C1, hC1⟩ := hF.2
  obtain ⟨C2, hC2⟩ := hH r a b
  refine ⟨C1 * B ^ r * C2, fun g hg y hy => ?_⟩
  obtain ⟨γ, hγ⟩ := hC2 g hg
  have h1 : 1 ≤ hh (rat γ * g) := (ha.one _).1
  have hy1 : 1 ≤ hh y := (ha.one y).1
  have hyB : hh y ≤ B := by
    have := hB y hy
    rwa [Real.norm_of_nonneg (by linarith)] at this
  have hC1n : 0 ≤ C1 := by
    have hp : 0 < hh (1 : G k m) ^ r := pow_pos (by linarith [(ha.one (1 : G k m)).1]) r
    by_contra hn
    exact absurd (le_trans (norm_nonneg _) (hC1 1)) (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 hn) hp))
  have e : F (g * y) = F (rat γ * g * y) := by rw [mul_assoc, hqF γ (g * y) (mem_fullRank_subgroup γ)]
  have hFb : ‖F (g * y)‖ ≤ C1 * hh (rat γ * g) ^ r * B ^ r := by
    rw [e]
    calc ‖F (rat γ * g * y)‖ ≤ C1 * hh (rat γ * g * y) ^ r := hC1 _
      _ ≤ C1 * (hh (rat γ * g) * hh y) ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [(ha.one (rat γ * g * y)).1])
            ((ha.one _).2.2.2 y) r) hC1n
      _ ≤ C1 * (hh (rat γ * g) * B) ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by nlinarith)
            (mul_le_mul_of_nonneg_left hyB (by linarith)) r) hC1n
      _ = C1 * hh (rat γ * g) ^ r * B ^ r := by rw [mul_pow, mul_assoc]
  have hHn := norm_nonneg (H g)
  have hB0 : (0:ℝ) ≤ B := le_trans (by linarith) hyB
  calc ‖F (g * y)‖ * ‖H g‖ ≤ C1 * hh (rat γ * g) ^ r * B ^ r * ‖H g‖ :=
        mul_le_mul_of_nonneg_right hFb hHn
    _ = C1 * B ^ r * (‖H g‖ * hh (rat γ * g) ^ r) := by ring
    _ ≤ C1 * B ^ r * C2 := mul_le_mul_of_nonneg_left hγ (mul_nonneg hC1n (pow_nonneg hB0 r))

end GeneralLinearForms.GodementJacquet.ConvolutionSelfAdjointBand

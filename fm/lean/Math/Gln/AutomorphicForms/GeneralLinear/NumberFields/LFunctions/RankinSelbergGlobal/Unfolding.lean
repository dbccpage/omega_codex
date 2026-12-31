import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.PartialCoefficientTower
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.WeightedUnfolding

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal

noncomputable section
namespace GeneralLinearForms.Pairs
namespace Unfold
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Main.Top
open GeneralLinearForms.RankinSelbergIntegrals (HasAllGauges)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {n m : ℕ}

variable {le : m ≤ n} {Φ : (Fin m → Ad K) → AdelicBoundedContinuous K n} {φ' : AdelicBoundedContinuous K m}
theorem sign_ne (c : ℤˣ) : (c.val : K) ≠ 0 := Int.cast_ne_zero.2 c.ne_zero

theorem integrable (hm : 0 < m) (h : IsFamily Φ φ') (c : ℤˣ) {s : ℂ} (hs : n + 1 ≤ s.re) : Integrable (unfolded le (c.val : K) Φ φ' s) (qm K m 0) := by
  refine int_zero hm (tow (le := le) h c) (hasAllGauges_tower hm h (sign_ne c)) (s := s - (n - m) / 2) ?_
  have : (m : ℝ) ≤ n := by exact_mod_cast le
  simp; linarith

theorem split (c : K) (s : ℂ) (g : G K m) : unfolded le c Φ φ' 0 g * exp (s * lnd g) = unfolded le c Φ φ' s g := by
  rw [unfolded, unfolded, mul_assoc, ← exp_add]; congr 2; ring

theorem weighted (hm : 0 < m) (h : IsFamily Φ φ') (c : ℤˣ) {ρ : ℝ → ℂ} (hρ : Measurable ρ) {σ : ℝ} (hσ : n + 1 ≤ σ) (h1 : ∀ x, ‖ρ x‖ ≤ Real.exp (σ * x)) (h2 : ∀ x, 0 ≤ x → ‖ρ x‖ ≤ 1) :
    ∫ g, unfolded le (c.val : K) Φ φ' 0 g * ρ (lnd g) ∂qm K m 0 = ∫ g, folded le (c.val : K) Φ φ' g * (exp ((0 - (n - m) / 2) * lnd g) * ρ (lnd g)) ∂qm K m m := by
  have mn : (m : ℝ) ≤ n := by exact_mod_cast le
  have e : ∀ x : ℝ, ‖exp ((0 - (n - m) / 2 : ℂ) * x)‖ = Real.exp (-((n - m) / 2) * x) := fun x => by rw [norm_exp]; simp
  rw [← unfold hm (tow (le := le) h c) (hasAllGauges_tower hm h (sign_ne c)) (rel hm h (sign_ne c)) (w := fun x => exp ((0 - (n - m) / 2) * x) * ρ x) (τ := σ - (n - m) / 2) (by fun_prop) (by linarith)
    (fun x => ?_) fun x hx => ?_]
  · simp only [unfolded, tower, mul_assoc]
  · rw [norm_mul, e, show (σ - (n - m) / 2) * x = -((n - m) / 2) * x + σ * x by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (h1 x) (Real.exp_pos _).le
  · rw [norm_mul, e]
    exact mul_le_one₀ (Real.exp_le_one_iff.2 (by nlinarith)) (norm_nonneg _) (h2 x hx)

end Unfold
open Unfold GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top in
theorem s_unfold (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : St_unfold K := by
  intro n m le Φ φ' hm h
  refine ⟨fun c s hs => integrable hm h c hs, fun Ψ ψ' h' H => ?_⟩
  have hl := measurable_logNormDet (K := K) (m := m)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨Z, dZ, hZ, -⟩ := s_DeepCharacters_St_ent _ (qm K m 0) (unfolded le 1 Φ φ' 0) (unfolded le (-1) Ψ ψ' 0) lnd 1 (n + 1) hl zero_le_one
    (fun σ hσ => by
      simp only [split]
      exact ⟨by simpa using integrable (le := le) hm h 1 (s := σ) hσ, by simpa using integrable (le := le) hm h' (-1) (s := σ) hσ⟩) (by
    rintro ρ hρ ⟨σ, hσ, h1⟩ ⟨σ', hσ', h2⟩
    have e : ∀ x : ℝ, ‖ρ (-x) * exp ((1 : ℝ) * x)‖ = ‖ρ (-x)‖ * Real.exp (1 * x) := fun x => by rw [norm_mul, norm_exp]; simp
    have a := weighted (le := le) hm h 1 hρ hσ h1 fun x hx => by
      have := h2 (-x)
      rw [neg_neg, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at this
      exact this.trans (Real.exp_le_one_iff.2 (by nlinarith))
    have b := weighted (le := le) hm h' (-1) (ρ := fun x => ρ (-x) * exp ((1 : ℝ) * x)) (by fun_prop) hσ' (fun x => e x ▸ h2 x) fun x hx => by
      rw [e]
      refine (mul_le_mul_of_nonneg_right (h1 _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by nlinarith)
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at a b
    rw [a, b, ← integral_comp_transposeInv (Θ := fun g => folded le (-1) Ψ ψ' g * _) ((folded_meas hm h' _).mul (by fun_prop)) fun γ g hγ => by simp only [folded_inv h' _ γ g hγ, logNormDet_rational_mul]]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [H g, Proofs₂.ContinuationDualIntegral.logNormDet_inverseTranspose (adelic_analysis_logarithm_statement K), neg_neg]
    have : exp ((n - m - 1 : ℂ) * lnd g) * exp ((0 - (n - m) / 2) * lnd g) = exp ((0 - (n - m) / 2 : ℂ) * (-lnd g : ℝ)) * exp ((1 : ℝ) * (-lnd g : ℝ)) := by
      rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
    linear_combination folded le (-1) Ψ ψ' (transposeInverse₃ g) * ρ (lnd g) * this)
  exact ⟨Z, dZ, fun s hs => by simpa only [split, ofReal_one] using hZ s hs⟩

end GeneralLinearForms.Pairs

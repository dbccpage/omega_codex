import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.SmoothingProduct
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Heights.Adelic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaugeEstimate
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GodementJacquet.AdelicHeight

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem one_le_archimedeanNorm (y : GL (Fin (m + 1)) (EE k)) : 1 ≤ nm y := by
  have h1 : (1 : ℝ) ≤ ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k))‖ := one_le_norm_one _
  have h2 : ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k))‖ ≤ ‖y.val‖ * ‖y.inv‖ := by
    rw [← y.val_inv]; exact norm_mul_le _ _
  have a := norm_nonneg y.val
  have b := norm_nonneg y.inv
  show 1 ≤ ‖y.val‖ + ‖y.inv‖
  by_contra h
  push Not at h
  nlinarith

variable {r : ℕ} {ν : Measure (GL (Fin (m + 1)) (EE k))} [ν.IsHaarMeasure] {κ : GL (Fin (m + 1)) (EE k) → ℂ} {V : G k (m + 1) → ℂ} {C₁ : ℝ}

theorem pt (ht : AdelicHeightRules k (m + 1)) (hV : ∀ g, ‖V g‖ ≤ C₁ * hh g ^ r) (g : G k (m + 1)) (x : GL (Fin (m + 1)) (EE k)) (z : ℂ) :
    ‖V (g * jE x) * z‖ₑ ≤ ENNReal.ofReal (|C₁| * (2 * hh g) ^ r) * (‖z‖ₑ * ENNReal.ofReal (nm x ^ r)) := by
  have p : ∀ g : G k (m + 1), 0 ≤ hh g := fun g => zero_le_one.trans (ht.one g).1
  have n1 := one_le_archimedeanNorm x
  have : ‖V (g * jE x)‖ ≤ |C₁| * (2 * hh g) ^ r * nm x ^ r := by
    refine (hV _).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (p _) r)).trans ?_)
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p _) (((ht.one g).2.2.2 _).trans ?_) r) (abs_nonneg _)
    rw [ht.jE]
    nlinarith [p g]
  rw [enorm_mul, mul_left_comm, mul_comm ‖z‖ₑ, ← ENNReal.ofReal_mul (by have := p g; positivity)]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal this

theorem integrable_translate_mul_kernel (hc : AdelicGLComponentProperties k (m + 1)) (ht : AdelicHeightRules k (m + 1)) (hκ : KDf r ν κ) (cV : Continuous V) (hV : ∀ g, ‖V g‖ ≤ C₁ * hh g ^ r) (g : G k (m + 1)) :
    Integrable (fun x => V (g * jE x) * κ x) ν := by
  refine ⟨((cV.comp (continuous_const.mul hc.cont.2.1)).measurable.mul hκ.1).aestronglyMeasurable, ?_⟩
  obtain ⟨C, hC⟩ := hκ.2 0
  have := hC 1 (by simp)
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_mul, inv_one] at this
  refine (lintegral_mono fun x => pt ht hV g x (κ x)).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (this.trans_lt ENNReal.ofReal_lt_top)

theorem int1 (hc : AdelicGLComponentProperties k (m + 1)) (ht : AdelicHeightRules k (m + 1)) (hκ : KDf r ν κ) (cV : Continuous V) (hV : ∀ g, ‖V g‖ ≤ C₁ * hh g ^ r) (g : G k (m + 1))
    (a : GL (Fin (m + 1)) (EE k)) : Integrable (fun x => V (g * jE x) * κ (a⁻¹ * x)) ν := by
  have := (integrable_translate_mul_kernel hc ht hκ cV hV (g * jE a)).comp_mul_left a⁻¹
  refine this.congr (Eventually.of_forall fun x => ?_)
  show V (g * jE a * jE (a⁻¹ * x)) * _ = _
  rw [mul_assoc, ← map_mul, mul_inv_cancel_left]

theorem shift (W : G k (m + 1) → ℂ) (hW : ∀ g, W g = ∫ x, V (g * jE x) * κ x ∂ν) (g : G k (m + 1)) (a : GL (Fin (m + 1)) (EE k)) :
    W (g * jE a) = ∫ x, V (g * jE x) * κ (a⁻¹ * x) ∂ν := by
  rw [hW, ← integral_mul_left_eq_self (fun x => V (g * jE x) * κ (a⁻¹ * x)) a]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show V (g * jE a * jE x) * _ = V (g * jE (a * x)) * κ (a⁻¹ * (a * x))
  rw [mul_assoc, ← map_mul, inv_mul_cancel_left]

theorem diff (hc : AdelicGLComponentProperties k (m + 1)) (ht : AdelicHeightRules k (m + 1)) (hκ : KDf r ν κ) (cV : Continuous V) (hV : ∀ g, ‖V g‖ ≤ C₁ * hh g ^ r)
    (W : G k (m + 1) → ℂ) (hW : ∀ g, W g = ∫ x, V (g * jE x) * κ x ∂ν) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : G k (m + 1)) (y : GL (Fin (m + 1)) (EE k)), ‖y.val - 1‖ ≤ 1 / 2 →
      ‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * W (g * jE (y ^ j))‖ ≤ C * hh g ^ r * ‖y.val - 1‖ ^ N := by
  obtain ⟨C, hC⟩ := hκ.2 N
  refine ⟨|C₁| * 2 ^ r * |C|, by positivity, fun g y hy => ?_⟩
  have p : 0 ≤ hh g := zero_le_one.trans (ht.one g).1
  have e : ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * W (g * jE (y ^ j)) =
      ∫ x, V (g * jE x) * ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * κ ((y ^ j)⁻¹ * x) ∂ν := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => by
      simpa only [mul_left_comm] using (int1 hc ht hκ cV hV g (y ^ j)).const_mul ((-1 : ℂ) ^ j * N.choose j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [shift W hW, ← integral_const_mul]
    simp only [mul_left_comm]
  rw [e, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun x => pt ht hV g x _).trans ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (hC y hy) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_pow]
  have : C * ‖y.val - 1‖ ^ N ≤ |C| * ‖y.val - 1‖ ^ N := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  calc _ ≤ |C₁| * (2 ^ r * hh g ^ r) * (|C| * ‖y.val - 1‖ ^ N) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.GaugeEstimate

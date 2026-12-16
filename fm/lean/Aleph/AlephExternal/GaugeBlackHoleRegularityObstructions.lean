/-
Bridge-external relocation into AlephExternal (AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Relativity/GaugeBlackHoleRegularityObstructions.lean at dbccpage/omega_codex pin abc966fa44fc3cbb13e1eb610407f4512f3e7779.
Statements preserved verbatim; Mathlib imports kept (this module is
Mathlib-bound and must NOT enter the Aleph aggregate). No forwarding
shim at the Sciences original (no-shims rule): deletion ledgered in
MIGRATION_LEDGER.md. Build fence: fm/lean lakefile has no Mathlib
require and AlephExternal is unrooted there; rooting proposal in
MIGRATION_LEDGER.md (additive lean_lib in the AlephMathlibBridge package).
-/
import Mathlib
import Math.Probability.EntropyDichotomy
import Math.QuantumInfo.NoSignalling

/-!
# Checks for the cosmology, black-hole entropy and regularity claims, pp.186-195

The oscillatory law, table inputs, area/level relation and proposed Page function
are supplied formulas. The entropy bound uses actual real logarithms and
normalized probabilities; interpreting them as density-operator eigenvalues is
a separate physical/mathematical bridge. The existing entropy definition and
integer partial-trace implementation are reused.

The erasure witnesses are exact matrix identities. Their Kraus interpretation
uses the usual quantum postulates; no evaporation dynamics is constructed.
Zeta rescaling is an actual derivative identity conditional on differentiability
and a supplied value at zero, not a construction of a geometric zeta function.
Earlier acceleration, distance-average and sign checks are reused by reference,
not copied. No claim of a full black-hole or cosmological model is made.
-/

open scoped BigOperators Topology ENNReal
open Filter MeasureTheory
namespace GaugeBlackHoleRegularityObstructions
noncomputable section

def oscillation (ε α φ z : ℝ) : ℝ :=
  1 + ε * Real.cos (α * Real.log (1 + z) + φ)

def expansionSquared (H₀ Ωm Ωt ε α φ z : ℝ) : ℝ :=
  H₀ ^ 2 * (Ωm * (1 + z) ^ 3 + Ωt * oscillation ε α φ z)

theorem oscillation_at_zero (ε α φ : ℝ) :
    oscillation ε α φ 0 = 1 + ε * Real.cos φ := by simp [oscillation]

theorem expansion_normalization (H₀ Ωm Ωt ε α φ : ℝ) (hH : H₀ ≠ 0)
    (hΩ : Ωm + Ωt = 1) :
    expansionSquared H₀ Ωm Ωt ε α φ 0 = H₀ ^ 2 ↔ Ωt * ε * Real.cos φ = 0 := by
  simp only [expansionSquared, oscillation_at_zero, add_zero, one_pow, mul_one]
  have hh : H₀ ^ 2 ≠ 0 := pow_ne_zero _ hH
  constructor
  · intro h
    have he : Ωm + Ωt * (1 + ε * Real.cos φ) = 1 :=
      (mul_left_cancel₀ hh (by simpa using h))
    nlinarith
  · intro h
    have he : Ωm + Ωt * (1 + ε * Real.cos φ) = 1 := by nlinarith
    rw [he, mul_one]

theorem table_normalization_counterexample :
    expansionSquared 1 (31/100) (69/100) (1/10) 1 0 0 = 1069/1000 := by
  norm_num [expansionSquared, oscillation]

theorem oscillation_derivative (ε α φ z : ℝ) (hz : 1 + z ≠ 0) :
    HasDerivAt (oscillation ε α φ)
      (-ε * α * Real.sin (α * Real.log (1 + z) + φ) / (1 + z)) z := by
  unfold oscillation
  convert (((((hasDerivAt_id z).const_add 1).log hz).const_mul α).add_const φ).cos.const_mul ε |>.const_add 1 using 1
  · rfl
  · dsimp
    ring

theorem oscillation_positive (ε α φ z : ℝ) (hε : |ε| < 1) :
    0 < oscillation ε α φ z := by
  have h := abs_mul ε (Real.cos (α * Real.log (1 + z) + φ))
  have hb : |ε * Real.cos (α * Real.log (1 + z) + φ)| ≤ |ε| := by
    rw [h]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hn := neg_abs_le (ε * Real.cos (α * Real.log (1 + z) + φ))
  unfold oscillation
  linarith

theorem quoted_Hubble_intervals_disjoint :
    (674/10 + 1/2 : ℚ) < 695/10 - 1 ∧
      (695/10 + 1 : ℚ) < 730/10 - 1 := by norm_num

theorem quoted_Hubble_combined_variance_ratios :
    (((695/10 - 674/10 : ℚ)^2) / (1^2 + (1/2)^2) = 441/125) ∧
    (((730/10 - 695/10 : ℚ)^2) / (1^2 + 1^2) = 49/8) := by norm_num

theorem printed_density_fractions_normalized :
    (31/100 + 69/100 : ℚ) = 1 := by norm_num

/- The information-theoretic bound is proved for arbitrary real probabilities,
not only the algebraic spectra used by the existing entropy module. -/
theorem entropy_term_upper (p d : ℝ) (hp : 0 ≤ p) (hd : 0 < d) :
    -p * Real.log p ≤ p * Real.log d + 1 / d - p := by
  by_cases hp0 : p = 0
  · simp [hp0, le_of_lt hd]
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have h := Real.self_sub_one_le_mul_log (mul_nonneg (le_of_lt hd) hp)
  rw [Real.log_mul (ne_of_gt hd) hp0] at h
  have he : d * (1 / d) = 1 := by field_simp
  nlinarith

theorem finite_entropy_bound {d : ℕ} (hd : 0 < d) (p : Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (∑ i, -p i * Real.log (p i)) ≤ Real.log d := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  calc
    (∑ i, -p i * Real.log (p i)) ≤
        ∑ i, (p i * Real.log d + 1 / (d : ℝ) - p i) :=
      Finset.sum_le_sum fun i _ => entropy_term_upper _ _ (hp i) hdR
    _ = Real.log d := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hs]
      simp [ne_of_gt hdR]

theorem existing_entropy_bound {d : ℕ} (hd : 0 < d) (s : C750B01.AlgebraicSpectrum d) :
    C750B01.entropy s ≤ Real.log d :=
  finite_entropy_bound hd s.p s.nonneg s.normalized

theorem area_level_relation (G k γ : ℝ) (hG : G ≠ 0) :
    (4 * G * (k + γ)) / (4 * G) = k + γ := by field_simp

theorem logarithmic_count_sublinear (γ : ℝ) :
    Tendsto (fun d : ℝ => Real.log d / (d + γ - 1)) atTop (𝓝 0) := by
  simpa [sub_eq_add_neg, add_assoc] using
    Real.tendsto_pow_log_div_mul_add_atTop 1 (γ - 1) 1 one_ne_zero

theorem claimed_area_leading_ratio :
    Tendsto (fun x : ℝ => (x - (1/2) * Real.log x) / x) atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hlog.const_mul (1/2 : ℝ))
  simp only [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  field_simp

def proposedPage (K m : ℕ) : ℝ := Real.log (min (K - m + 1) (m + 1) : ℕ)

theorem proposedPage_endpoints (K : ℕ) :
    proposedPage K 0 = 0 ∧ proposedPage K K = 0 := by simp [proposedPage]

theorem proposedPage_reflection (K m : ℕ) (hm : m ≤ K) :
    proposedPage K (K - m) = proposedPage K m := by
  unfold proposedPage
  rw [Nat.sub_sub_self hm, min_comm]

theorem proposedPage_odd_two_peaks (n : ℕ) :
    proposedPage (2*n+1) n = Real.log (n+1 : ℕ) ∧
    proposedPage (2*n+1) (n+1) = Real.log (n+1 : ℕ) := by
  have h1 : min (2*n+1-n+1) (n+1) = n+1 := by omega
  have h2 : min (2*n+1-(n+1)+1) (n+1+1) = n+1 := by omega
  constructor
  · exact congrArg (fun t : ℕ => Real.log (t : ℝ)) h1
  · exact congrArg (fun t : ℕ => Real.log (t : ℝ)) h2

theorem tensor_count_exceeds_initial (K m : ℕ) (hm : 0 < m) (hK : m < K) :
    K + 1 < (K - m + 1) * (m + 1) := by
  have hk : K = (K - m) + m := by omega
  have hp : 0 < (K-m)*m := Nat.mul_pos (by omega) hm
  nlinarith

def productProjector : NoSignalling.Matrix4 :=
  NoSignalling.tensorComp (NoSignalling.elementary2 .zero .zero)
    (NoSignalling.elementary2 .zero .zero)

theorem productProjector_marginal :
    NoSignalling.partialTraceB productProjector = NoSignalling.elementary2 .zero .zero := by
  funext i j
  cases i <;> cases j <;> rfl

theorem productProjector_normalized : NoSignalling.tr4 productProjector = 1 := by decide

theorem productProjector_idempotent :
    NoSignalling.mul4 productProjector productProjector = productProjector := by
  funext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> rfl

def pureSpectrum : C750B01.AlgebraicSpectrum 2 where
  p := ![1,0]
  nonneg := by intro i; fin_cases i <;> norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  algebraic := by
    intro i; fin_cases i
    · exact isAlgebraic_one
    · exact isAlgebraic_zero

theorem product_spectrum_entropy_zero : C750B01.entropy pureSpectrum = 0 := by
  norm_num [C750B01.entropy, pureSpectrum, Fin.sum_univ_succ]

theorem product_state_not_proposed_Page :
    C750B01.entropy pureSpectrum ≠ proposedPage 2 1 := by
  rw [product_spectrum_entropy_zero]
  norm_num [proposedPage]
  exact ne_of_lt (Real.log_pos (by norm_num : (1:ℝ)<2))

def erase (ρ : NoSignalling.Matrix2) : NoSignalling.Matrix2 :=
  NoSignalling.mul2
    (NoSignalling.mul2 (NoSignalling.elementary2 .zero .zero) ρ)
    (NoSignalling.elementary2 .zero .zero) +
  NoSignalling.mul2
    (NoSignalling.mul2 (NoSignalling.elementary2 .zero .one) ρ)
    (NoSignalling.elementary2 .one .zero)

theorem erasure_Kraus_completeness :
    NoSignalling.mul2 (NoSignalling.elementary2 .zero .zero)
      (NoSignalling.elementary2 .zero .zero) +
    NoSignalling.mul2 (NoSignalling.elementary2 .one .zero)
      (NoSignalling.elementary2 .zero .one) = NoSignalling.id2 := by
  funext i j
  cases i <;> cases j <;> rfl

theorem erase_two_distinct_pure_inputs :
    erase (NoSignalling.elementary2 .zero .zero) = NoSignalling.elementary2 .zero .zero ∧
    erase (NoSignalling.elementary2 .one .one) = NoSignalling.elementary2 .zero .zero := by
  constructor <;> funext i j <;> cases i <;> cases j <;> rfl

theorem erase_not_injective : ¬ Function.Injective erase := by
  intro h
  have he := h (erase_two_distinct_pure_inputs.1.trans erase_two_distinct_pure_inputs.2.symm)
  have hc := congrFun (congrFun he .zero) .zero
  norm_num [NoSignalling.elementary2] at hc

def scaledZeta (ζ : ℝ → ℝ) (μ s : ℝ) : ℝ :=
  Real.exp (2 * Real.log μ * s) * ζ s

theorem scaledZeta_derivative (ζ : ℝ → ℝ) (ζ' μ : ℝ)
    (hζ : HasDerivAt ζ ζ' 0) :
    HasDerivAt (scaledZeta ζ μ) (2 * Real.log μ * ζ 0 + ζ') 0 := by
  unfold scaledZeta
  convert (((hasDerivAt_id (0:ℝ)).const_mul (2 * Real.log μ)).exp.mul hζ) using 1
  · rfl
  · simp

theorem logdet_scale_shift (ζ : ℝ → ℝ) (ζ' μ b : ℝ)
    (hζ : HasDerivAt ζ ζ' 0) (hzero : ζ 0 = -b) :
    -deriv (scaledZeta ζ μ) 0 = -ζ' + 2*b*Real.log μ := by
  rw [(scaledZeta_derivative ζ ζ' μ hζ).deriv, hzero]
  ring

theorem nonzero_kernel_scale_dependence (ζ : ℝ → ℝ) (ζ' b : ℝ)
    (hζ : HasDerivAt ζ ζ' 0) (hzero : ζ 0 = -b) (hb : b ≠ 0) :
    -deriv (scaledZeta ζ 2) 0 ≠ -ζ' := by
  rw [logdet_scale_shift ζ ζ' 2 b hζ hzero]
  have hl : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  intro h
  have : 2*b*Real.log 2 = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact hb ((mul_eq_zero.mp h).resolve_left (by norm_num))
  · exact hl h

theorem zero_kernel_scale_independence (ζ : ℝ → ℝ) (ζ' μ : ℝ)
    (hζ : HasDerivAt ζ ζ' 0) (hzero : ζ 0 = 0) :
    -deriv (scaledZeta ζ μ) 0 = -ζ' := by
  simpa using logdet_scale_shift ζ ζ' μ 0 hζ (by simpa using hzero)

theorem unconstrained_zero_mode_integral_diverges :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(0 : ℝ) * x^2))) = ∞ := by
  simp

theorem vacuum_equation_of_state (ρ : ℝ) (hρ : ρ ≠ 0) : (-ρ) / ρ = -1 := by
  field_simp

theorem zero_density_ratio_not_minus_one : (-(0:ℝ)) / 0 ≠ -1 := by norm_num

end
end GaugeBlackHoleRegularityObstructions

#print axioms GaugeBlackHoleRegularityObstructions.oscillation_at_zero
#print axioms GaugeBlackHoleRegularityObstructions.expansion_normalization
#print axioms GaugeBlackHoleRegularityObstructions.table_normalization_counterexample
#print axioms GaugeBlackHoleRegularityObstructions.oscillation_derivative
#print axioms GaugeBlackHoleRegularityObstructions.oscillation_positive
#print axioms GaugeBlackHoleRegularityObstructions.quoted_Hubble_intervals_disjoint
#print axioms GaugeBlackHoleRegularityObstructions.quoted_Hubble_combined_variance_ratios
#print axioms GaugeBlackHoleRegularityObstructions.printed_density_fractions_normalized
#print axioms GaugeBlackHoleRegularityObstructions.entropy_term_upper
#print axioms GaugeBlackHoleRegularityObstructions.finite_entropy_bound
#print axioms GaugeBlackHoleRegularityObstructions.existing_entropy_bound
#print axioms GaugeBlackHoleRegularityObstructions.area_level_relation
#print axioms GaugeBlackHoleRegularityObstructions.logarithmic_count_sublinear
#print axioms GaugeBlackHoleRegularityObstructions.claimed_area_leading_ratio
#print axioms GaugeBlackHoleRegularityObstructions.proposedPage_endpoints
#print axioms GaugeBlackHoleRegularityObstructions.proposedPage_reflection
#print axioms GaugeBlackHoleRegularityObstructions.proposedPage_odd_two_peaks
#print axioms GaugeBlackHoleRegularityObstructions.tensor_count_exceeds_initial
#print axioms GaugeBlackHoleRegularityObstructions.productProjector_marginal
#print axioms GaugeBlackHoleRegularityObstructions.productProjector_normalized
#print axioms GaugeBlackHoleRegularityObstructions.productProjector_idempotent
#print axioms GaugeBlackHoleRegularityObstructions.product_spectrum_entropy_zero
#print axioms GaugeBlackHoleRegularityObstructions.product_state_not_proposed_Page
#print axioms GaugeBlackHoleRegularityObstructions.erasure_Kraus_completeness
#print axioms GaugeBlackHoleRegularityObstructions.erase_two_distinct_pure_inputs
#print axioms GaugeBlackHoleRegularityObstructions.erase_not_injective
#print axioms GaugeBlackHoleRegularityObstructions.scaledZeta_derivative
#print axioms GaugeBlackHoleRegularityObstructions.logdet_scale_shift
#print axioms GaugeBlackHoleRegularityObstructions.nonzero_kernel_scale_dependence
#print axioms GaugeBlackHoleRegularityObstructions.zero_kernel_scale_independence
#print axioms GaugeBlackHoleRegularityObstructions.unconstrained_zero_mode_integral_diverges
#print axioms GaugeBlackHoleRegularityObstructions.vacuum_equation_of_state
#print axioms GaugeBlackHoleRegularityObstructions.zero_density_ratio_not_minus_one


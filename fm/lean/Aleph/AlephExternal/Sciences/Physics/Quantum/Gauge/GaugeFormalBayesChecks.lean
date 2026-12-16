import Aleph.Sciences.Quantum.Gauge.GaugeAuthorForcingCore
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeFormalBayesChecks

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeFormalBayesChecks.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: 39a10975af01b0cbca4ec84a6435958a60aecae1d571c4b10c3ae96efd542565
-/

/-!
Checks for PDF pp. 226-233. The author's reconstructed kernels are reused.
Countermodels concern the formal abstractions, not unspecified physical
models. Statistical inputs are the manuscript's supplied numbers; proving
their arithmetic does not establish a likelihood for the physical theory.
The Gaussian comparison uses Mathlib's normalized Gaussian density.
-/
noncomputable section
open scoped BigOperators NNReal
namespace GaugeFormalBayesChecks

def halfLineSetup : TUFT.HolonomySetup where
  Charge := ℝ
  Phase := Bool
  Loop := Unit
  triv := false
  Chi := fun q phase => phase = false ∨ 0 ≤ q
  chi_triv := fun _ => Or.inl rfl

theorem half_line_admissible (q : ℝ) :
    TUFT.admissible halfLineSetup (fun _ => true) q ↔ 0 ≤ q := by
  simp [TUFT.admissible, halfLineSetup]

theorem half_line_has_rejected_charge :
    ¬ TUFT.admissible halfLineSetup (fun _ => true) (-1 : ℝ) := by
  rw [half_line_admissible]
  norm_num

theorem half_line_allows_every_positive_real (q : ℝ) (hq : 0 < q) :
    TUFT.admissible halfLineSetup (fun _ => true) q :=
  (half_line_admissible q).2 hq.le

theorem half_line_holonomy_nontrivial :
    ¬ (∀ _gamma : Unit, (true : Bool) = halfLineSetup.triv) :=
  TUFT.charge_quantization_forces_holonomy
    halfLineSetup (fun _ => true) (-1 : ℝ) half_line_has_rejected_charge

def pointCategory : TUFT.HoCat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()

def pointBundles : TUFT.BundleFunctor pointCategory where
  Bun := fun _ => Unit
  pull := fun _ _ => ()
  pull_id := fun E => (Subsingleton.elim _ E)
  pull_comp := fun _ _ _ => rfl

def pointClassifies : TUFT.Classifies pointCategory pointBundles () where
  E := ()
  classify := fun _ => ()
  pull_classify := fun {_} b => by
    change (() : Unit) = b
    exact Subsingleton.elim _ _
  classify_pull := fun {_} f => by
    change (() : Unit) = f
    exact Subsingleton.elim _ _

theorem formal_completeness_has_trivial_model :
    ∀ b : Unit, ∃ f : pointCategory.Hom () (), pointBundles.pull f pointClassifies.E = b :=
  TUFT.every_field_configuration_is_in_the_bundle
    pointCategory pointBundles pointClassifies ()

theorem forgetting_a_field_label_is_not_injective :
    ¬ Function.Injective (Prod.fst : Unit × Bool → Unit) := by
  intro h
  have hc := congrArg Prod.snd (h (a₁ := ((), false)) (a₂ := ((), true)) rfl)
  cases hc

theorem surjectivity_does_not_supply_uniqueness :
    Function.Surjective (fun _ : Bool => ()) ∧
      ¬ Function.Injective (fun _ : Bool => ()) := by
  constructor
  · intro y
    exact ⟨false, Subsingleton.elim _ _⟩
  · intro h
    have hc := h (a₁ := false) (a₂ := true) rfl
    cases hc

theorem real_affine_second_difference (f : ℝ → ℝ) (c₀ c₁ x h : ℝ) :
    (f (x-h) + c₀ + c₁*(x-h)) - 2*(f x + c₀ + c₁*x) +
      (f (x+h) + c₀ + c₁*(x+h)) =
      f (x-h) - 2*f x + f (x+h) := by ring

theorem listed_constraint_count :
    ([6, 3, 6, 4, 1, 1, 1] : List ℕ).sum = 22 := by norm_num

theorem listed_constraint_count_not_thirty :
    ([6, 3, 6, 4, 1, 1, 1] : List ℕ).sum ≠ 30 := by norm_num

theorem mean_does_not_determine_sum_squares :
    ((0 : ℝ) + 1/5) / 2 = 1/10 ∧
      (0 : ℝ)^2 + (1/5)^2 ≠ 2 * (1/10)^2 := by norm_num

theorem sum_squared_deviations {ι : Type*} (s : Finset ι) (r : ι → ℝ) (m : ℝ) :
    ∑ i ∈ s, (r i - m)^2 =
      (∑ i ∈ s, (r i)^2) - 2*m*(∑ i ∈ s, r i) + s.card*m^2 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- The ratio of two normalized, zero-mean Gaussian densities.
Both the numerator and the alternative contribute an exponential term. -/
theorem gaussian_density_ratio (vt va : ℝ≥0) (ht : vt ≠ 0) (ha : va ≠ 0) (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 vt x /
        ProbabilityTheory.gaussianPDFReal 0 va x =
      (Real.sqrt (2*Real.pi*(va : ℝ)) / Real.sqrt (2*Real.pi*(vt : ℝ))) *
        Real.exp (-(x^2)/(2*(vt : ℝ)) + (x^2)/(2*(va : ℝ))) := by
  have hst : Real.sqrt (2*Real.pi*(vt : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < vt := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
    positivity
  have hsa : Real.sqrt (2*Real.pi*(va : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < va := by exact_mod_cast (pos_iff_ne_zero.mpr ha)
    positivity
  rw [ProbabilityTheory.gaussianPDFReal, ProbabilityTheory.gaussianPDFReal]
  simp only [sub_zero]
  rw [show -(x^2)/(2*(vt : ℝ)) + (x^2)/(2*(va : ℝ)) =
      -(x^2)/(2*(vt : ℝ)) - (-(x^2)/(2*(va : ℝ))) by ring, Real.exp_sub]
  field_simp

theorem gaussian_exponent_for_printed_scales (x : ℝ) :
    -(x^2)/(2*(1/10)^2) + (x^2)/(2*(1:ℝ)^2) = -(99/2)*x^2 := by ring

theorem printed_exponent_differs_at_nonzero_residual :
    (-(99/2 : ℝ)*(1/10)^2) ≠ (-(1/2 : ℝ)*(1/10)^2) := by norm_num

theorem printed_bayes_factor_upper_bound (n : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    (10 : ℝ)^n * Real.exp (-q/2) ≤ 10^n := by
  have he : Real.exp (-q/2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 10) n]

theorem category_exponents_exceed_printed_counts :
    (4 : ℚ) > 3 ∧ (71/10 : ℚ) > 6 ∧ (63/10 : ℚ) > 4 ∧
      (36/10 : ℚ) > 1 ∧ (25/10 : ℚ) > 1 := by norm_num

theorem category_exponents_sum :
    (59/10 + 4 + 71/10 + 63/10 + 36/10 + 1 + 25/10 : ℚ) = 152/5 := by norm_num

def posterior (bayes prior : ℝ) : ℝ :=
  bayes * prior / (bayes * prior + (1-prior))

theorem posterior_gap_from_printed_inputs :
    1 - posterior (86 * 10^28) (1/10^6) =
      999999 / (86 * 10^28 + 999999 : ℝ) := by norm_num [posterior]

theorem posterior_gap_bounds :
    1/10^24 < 1 - posterior (86 * 10^28) (1/10^6) ∧
      1 - posterior (86 * 10^28) (1/10^6) < 2/10^24 := by norm_num [posterior]

theorem printed_posterior_gap_incorrect :
    1 - posterior (86 * 10^28) (1/10^6) ≠ (12/10^18 : ℝ) := by norm_num [posterior]

theorem printed_posterior_lower_bound_still_holds_conditionally :
    1 - 2/10^17 < posterior (86 * 10^28) (1/10^6) := by norm_num [posterior]

#print axioms half_line_admissible
#print axioms half_line_has_rejected_charge
#print axioms half_line_allows_every_positive_real
#print axioms half_line_holonomy_nontrivial
#print axioms formal_completeness_has_trivial_model
#print axioms forgetting_a_field_label_is_not_injective
#print axioms surjectivity_does_not_supply_uniqueness
#print axioms real_affine_second_difference
#print axioms listed_constraint_count
#print axioms listed_constraint_count_not_thirty
#print axioms mean_does_not_determine_sum_squares
#print axioms sum_squared_deviations
#print axioms gaussian_density_ratio
#print axioms gaussian_exponent_for_printed_scales
#print axioms printed_exponent_differs_at_nonzero_residual
#print axioms printed_bayes_factor_upper_bound
#print axioms category_exponents_exceed_printed_counts
#print axioms category_exponents_sum
#print axioms posterior_gap_from_printed_inputs
#print axioms posterior_gap_bounds
#print axioms printed_posterior_gap_incorrect
#print axioms printed_posterior_lower_bound_still_holds_conditionally
end GaugeFormalBayesChecks


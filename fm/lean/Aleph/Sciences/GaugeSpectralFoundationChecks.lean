import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeSpectralFoundationChecks

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeSpectralFoundationChecks.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: f3d63991ee4299d2c035f417c4909e0d2a154c16f293398335142bd735ef476c
-/

/-!
Bounded checks for Nielsen PDF pp.86–95. The analytic spectra, spin bundles and
physical interpretation are NOT formalized here. Spectral arithmetic below
takes the published unit-round-sphere formulas as explicit numerical inputs.
The intertwiner theorem uses actual Mathlib representations; its application
to forms and spinors still requires the written geometric identification.
-/

namespace GaugeSpectralFoundationChecks

open scoped NNReal

/-- A representation-kernel mismatch kills every equivariant linear map.
No geometric spin representation is silently assumed in this statement. -/
theorem kernel_element_intertwiner_zero
    {G V W : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ G V) (σ : Representation ℝ G W)
    (g : G) (hρ : ∀ v, ρ g v = v) (hσ : ∀ w, σ g w = -w)
    (f : Representation.IntertwiningMap ρ σ) : f = 0 := by
  ext v
  have h : f v = -f v := by
    simpa only [hρ, hσ] using
      Representation.IntertwiningMap.isIntertwining ρ σ f g v
  have hz : (2 : ℝ) • f v = 0 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

/-- The central pair acts trivially in the left-right matrix model of the base.
Membership of -I in SU(2) is already checked in GaugeDeterminantInformationLoss. -/
theorem double_central_matrix_action (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (-1 : Matrix (Fin 2) (Fin 2) ℂ) * X * (-1) = X := by
  simp

/-- Even the manuscript's own negative branch contradicts its common +1/2 shift. -/
theorem printed_negative_shift_fails (k : ℝ) :
    -(k + 1) + 1 / 2 ≠ -(k + 3 / 2) := by
  intro h
  linarith

/-- The correctly indexed positive and negative branches require opposite shifts. -/
theorem corrected_branch_shifts (k : ℝ) :
    (k + 2) - 1 / 2 = k + 3 / 2 ∧
    -(k + 2) + 1 / 2 = -(k + 3 / 2) := by
  constructor <;> ring

/-- No scalar shift matches both correctly indexed signed branches. -/
theorem no_common_signed_shift (k c : ℝ) :
    ¬ ((k + 2) + c = k + 3 / 2 ∧
       -(k + 2) + c = -(k + 3 / 2)) := by
  rintro ⟨hp, hn⟩
  linarith

/-- Supplied coexact-curl and spin-Dirac multiplicity formulas differ at every level. -/
theorem supplied_multiplicities_differ (k : ℕ) :
    (k + 1) * (k + 2) < (k + 1) * (k + 3) := by
  nlinarith

/-- Squaring a linear operator squares its eigenvalue; it does not retain it. -/
theorem squared_operator_eigenvalue
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V) (v : V) (lam : ℝ) (h : B v = lam • v) :
    (B.comp B) v = lam ^ 2 • v := by
  simp only [LinearMap.comp_apply, h, map_smul, smul_smul, pow_two]

/-- A negative signed spectral value cannot be the square of a real mass. -/
theorem negative_value_not_real_mass_square (lam m : ℝ) (hneg : lam < 0) :
    m ^ 2 ≠ lam := by
  nlinarith [sq_nonneg m]

/-- Actual Mathlib density: an unhalved unit quadratic has variance one-half. -/
theorem unhalved_quadratic_gaussian_density (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 (1 / 2 : ℝ≥0) x =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-(x ^ 2)) := by
  change (Real.sqrt (2 * Real.pi * (1 / 2 : ℝ)))⁻¹ *
    Real.exp (-(x - 0) ^ 2 / (2 * (1 / 2 : ℝ))) = _
  rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring]
  norm_num

/-- The variance is proved for the actual Gaussian measure, not a named scalar. -/
theorem unhalved_quadratic_gaussian_variance :
    ProbabilityTheory.variance (fun x : ℝ ↦ x)
      (ProbabilityTheory.gaussianReal 0 (1 / 2 : ℝ≥0)) = (1 / 2 : ℝ) := by
  simp

end GaugeSpectralFoundationChecks

#print axioms GaugeSpectralFoundationChecks.kernel_element_intertwiner_zero
#print axioms GaugeSpectralFoundationChecks.double_central_matrix_action
#print axioms GaugeSpectralFoundationChecks.printed_negative_shift_fails
#print axioms GaugeSpectralFoundationChecks.corrected_branch_shifts
#print axioms GaugeSpectralFoundationChecks.no_common_signed_shift
#print axioms GaugeSpectralFoundationChecks.supplied_multiplicities_differ
#print axioms GaugeSpectralFoundationChecks.squared_operator_eigenvalue
#print axioms GaugeSpectralFoundationChecks.negative_value_not_real_mass_square
#print axioms GaugeSpectralFoundationChecks.unhalved_quadratic_gaussian_density
#print axioms GaugeSpectralFoundationChecks.unhalved_quadratic_gaussian_variance


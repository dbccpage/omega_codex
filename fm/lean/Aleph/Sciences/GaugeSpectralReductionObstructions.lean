import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeSpectralReductionObstructions

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeSpectralReductionObstructions.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-full-or-basic-shim-fence.
AuthorityEffect: None. Original sha256: 0901e0e2af01ecc0cb5ae8a3f2eade982a54b657ca8ad28e2f744acf2c189a82
-/

/-!
Exact algebraic checks for PDF pp. 96, 97, 100 and 104.

The quadratic-form result is the pointwise signature obstruction to the
printed Riemannian-to-Lorentzian submersion premise. The passage from tangent
metrics to manifold submersions is written, not formalized here. Two integer
checks refute the printed arithmetic implications without asserting any
actual spectral branching or a KAM theorem. The final identities track the
sign and factor in an inverse-square-root determinant exponent; they do not
establish the manuscript's determinant asymptotic or its mass identification.
-/
noncomputable section
namespace GaugeSpectralReductionObstructions

theorem no_surjective_nonnegative_pullback
    {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (q : QuadraticForm ℝ V) (r : QuadraticForm ℝ W)
    (hq : ∀ v, 0 ≤ q v) (hr : ∃ w, r w < 0)
    (f : V →ₗ[ℝ] W) (hmetric : r.comp f = q) :
    ¬ Function.Surjective f := by
  intro hsurj
  obtain ⟨w, hw⟩ := hr
  obtain ⟨v, hv⟩ := hsurj w
  have hvalue := congrArg (fun Q : QuadraticForm ℝ V => Q v) hmetric
  simp only [QuadraticMap.comp_apply, hv] at hvalue
  have := hq v
  linarith

def lorentzPlane : QuadraticForm ℝ (Fin 2 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ![1, -1]

theorem lorentz_negative_direction : lorentzPlane ![0, 1] = -1 := by
  norm_num [lorentzPlane, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]

theorem no_lorentz_plane_quotient
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) (hq : ∀ v, 0 ≤ q v)
    (f : V →ₗ[ℝ] (Fin 2 → ℝ)) (hmetric : lorentzPlane.comp f = q) :
    ¬ Function.Surjective f := by
  apply no_surjective_nonnegative_pullback q lorentzPlane hq _ f hmetric
  exact ⟨![0, 1], by rw [lorentz_negative_direction]; norm_num⟩

theorem positive_eigenvector_not_plus_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (lam : ℝ) (hlam : 0 < lam)
    (v : V) (hv : v ≠ 0) (heigen : A v = lam • v) :
    A v + lam • v ≠ 0 := by
  rw [heigen, ← add_smul]
  exact smul_ne_zero (by linarith) hv

theorem claimed_minmax_bound_insufficient :
    ∃ n k ell : ℕ, n = 5 ∧ k = 1 ∧ ell = 2 ∧
      ell * (ell + 2) ≤ k * (k + 2 * n - 2) ∧ ¬ ell ≤ k := by
  exact ⟨5, 1, 2, by norm_num⟩

theorem claimed_dimension_exceeds_two_at_every_positive_level
    (k : ℕ) (hk : 1 ≤ k) : 2 < (2 * k + 1) ^ 2 - 1 := by
  have h : 9 ≤ (2 * k + 1) ^ 2 := by nlinarith
  omega

theorem inverse_sqrt_determinant_exponent (a c : ℝ) :
    -(a - c) / 2 = -a / 2 + c / 2 := by ring

theorem inverse_sqrt_exponent_not_claimed_suppression
    (a c : ℝ) (hc : 0 < c) : -a / 2 + c / 2 ≠ -a / 2 - c := by
  linarith

end GaugeSpectralReductionObstructions

#print axioms GaugeSpectralReductionObstructions.no_surjective_nonnegative_pullback
#print axioms GaugeSpectralReductionObstructions.lorentz_negative_direction
#print axioms GaugeSpectralReductionObstructions.no_lorentz_plane_quotient
#print axioms GaugeSpectralReductionObstructions.positive_eigenvector_not_plus_zero
#print axioms GaugeSpectralReductionObstructions.claimed_minmax_bound_insufficient
#print axioms GaugeSpectralReductionObstructions.claimed_dimension_exceeds_two_at_every_positive_level
#print axioms GaugeSpectralReductionObstructions.inverse_sqrt_determinant_exponent
#print axioms GaugeSpectralReductionObstructions.inverse_sqrt_exponent_not_claimed_suppression

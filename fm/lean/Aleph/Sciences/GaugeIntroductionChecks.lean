import Mathlib.LinearAlgebra.Projection
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeIntroductionChecks

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeIntroductionChecks.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-full-or-basic-shim-fence.
AuthorityEffect: None. Original sha256: ecf9433383ccd304865fe68f21531caecb67c063a8aa9ffaf9c6f1c93c8c1fc0
-/

/-!
Pointwise and exact counterexamples for the introduction, PDF pp. 7 and 12.
The linear functional models a contact form at one point. No contact
manifold, global Reeb flow or physical field identification is constructed.
The data-fit example refutes a universal parameter-count assertion; it
does not infer how the manuscript's numerical formulas were selected.
-/
noncomputable section
namespace GaugeIntroductionChecks

theorem normalized_vector_not_horizontal
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (alpha : V →ₗ[ℝ] ℝ) (r : V) (hr : alpha r = 1) :
    r ∉ LinearMap.ker alpha := by
  intro h
  have hz : alpha r = 0 := LinearMap.mem_ker.mp h
  rw [hr] at hz
  norm_num at hz

theorem nonzero_scaled_normalized_vector_not_horizontal
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (alpha : V →ₗ[ℝ] ℝ) (r : V) (hr : alpha r = 1)
    (c : ℝ) (hc : c ≠ 0) :
    c • r ∉ LinearMap.ker alpha := by
  intro h
  have hz : alpha (c • r) = 0 := LinearMap.mem_ker.mp h
  apply hc
  simpa [map_smul, hr] using hz

/-- Two coefficients fit arbitrarily many distinct real abscissas exactly. -/
theorem arbitrarily_many_points_fit_two_coefficients (n : ℕ) :
    2 < n + 3 ∧
      Function.Injective (fun i : Fin (n + 3) => (i.val : ℝ)) ∧
      ∃ a b : ℝ, ∀ i : Fin (n + 3),
        a * (i.val : ℝ) + b = 2 * (i.val : ℝ) + 1 := by
  constructor
  · omega
  constructor
  · intro i j h
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at h
    exact_mod_cast h
  · exact ⟨2, 1, fun _ => rfl⟩

/-- Fitting arbitrary data and fitting a particular data set differ. -/
theorem some_three_point_data_have_no_affine_fit :
    ¬ ∃ a b : ℝ, a * 0 + b = 0 ∧ a * 1 + b = 0 ∧ a * 2 + b = 1 := by
  rintro ⟨a, b, h0, h1, h2⟩
  norm_num at h0
  subst b
  norm_num at h1
  subst a
  norm_num at h2

#print axioms normalized_vector_not_horizontal
#print axioms nonzero_scaled_normalized_vector_not_horizontal
#print axioms arbitrarily_many_points_fit_two_coefficients
#print axioms some_three_point_data_have_no_affine_fit

end GaugeIntroductionChecks


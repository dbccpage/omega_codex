import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeNeutrinoModeObstructions

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeNeutrinoModeObstructions.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: f7d01356c6538e0aafc91d3df05fe3880edfc233bbab8ae8fa5194154eef0a75
-/

/-!
Checks for PDF pages 136-145. The Hilbert-space Hessian is the actual second
Frechet derivative of the squared norm; identifying a smooth torsion field
with its L2 realization and choosing the variational variable remain explicit
geometric inputs. Fourier modes use Mathlib's continuous maps on AddCircle,
not a finite surrogate. The relation to the manuscript's star-d operator on
the unit circle remains a coordinate identification. Numerical mass strings
and the 2024 PDG interval are supplied inputs, not measurements proved here.
No particle-spectrum, spin-statistics, or confinement theorem is claimed.
-/

noncomputable section
namespace GaugeNeutrinoModeObstructions

theorem norm_squared_hessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    fderiv ℝ (fderiv ℝ (fun y : E => ‖y‖ ^ 2)) x =
      (2 : ℝ) • (innerSL ℝ (E := E)) := by
  rw [fderiv_norm_sq]
  simpa only [FunLike.coe_smul, two_smul] using
    (((2 : ℝ) • (innerSL ℝ (E := E))).hasFDerivAt (x := x)).fderiv

theorem norm_squared_hessian_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x h k : E) :
    (fderiv ℝ (fderiv ℝ (fun y : E => ‖y‖ ^ 2)) x) h k = 2 * inner ℝ h k := by
  rw [norm_squared_hessian]
  rfl

theorem printed_neutrino_coefficient_lt :
    Real.exp (-10341 / 400000 : ℝ) * Real.sqrt 5 < Real.sqrt 5 := by
  have he : Real.exp (-10341 / 400000 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]

theorem common_prefactor_forces_same_slope (A B a b : ℝ) (hA : A ≠ 0)
    (h1 : A * Real.exp a = B * Real.exp b)
    (h2 : A * Real.exp (2 * a) = B * Real.exp (2 * b)) : a = b := by
  rw [two_mul a, two_mul b, Real.exp_add, Real.exp_add] at h2
  have hz : A * Real.exp a * (Real.exp a - Real.exp b) = 0 := by
    nlinarith [congrArg (fun t : ℝ => t * Real.exp b) h1]
  have hc : A * Real.exp a ≠ 0 := mul_ne_zero hA (Real.exp_ne_zero a)
  exact Real.exp_injective (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc))

theorem printed_neutrino_prefactor_impossible (A : ℝ) (hA : A ≠ 0) :
    ¬ ∃ B : ℝ,
      A * Real.exp (Real.exp (-10341 / 400000) * Real.sqrt 5) = B * Real.exp (Real.sqrt 5) ∧
      A * Real.exp (2 * (Real.exp (-10341 / 400000) * Real.sqrt 5)) =
        B * Real.exp (2 * Real.sqrt 5) := by
  rintro ⟨B, h1, h2⟩
  exact (ne_of_lt printed_neutrino_coefficient_lt)
    (common_prefactor_forces_same_slope A B _ _ hA h1 h2)

theorem circle_fourier_derivative (n : ℤ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => fourier n (x : AddCircle (2 * Real.pi)))
      (Complex.I * n * fourier n (t : AddCircle (2 * Real.pi))) t := by
  have h := hasDerivAt_fourier (2 * Real.pi) n t
  convert h using 1
  push_cast
  field_simp

theorem circle_second_mode_not_first_eigenvalue :
    deriv (fun x : ℝ => fourier (2 : ℤ) (x : AddCircle (2 * Real.pi))) 0 ≠
      Complex.I * fourier (2 : ℤ) (0 : AddCircle (2 * Real.pi)) := by
  rw [(circle_fourier_derivative 2 0).deriv]
  norm_num [fourier_eval_zero]

theorem circle_all_modes_nonzero (n : ℤ) :
    (fourier n : C(AddCircle (2 * Real.pi), ℂ)) ≠ 0 := by
  intro h
  have hz := congrArg (fun f : C(AddCircle (2 * Real.pi), ℂ) => f 0) h
  simp at hz

theorem imaginary_eigenvalue_has_nonzero_square :
    Complex.I.re = 0 ∧ -(Complex.I ^ 2) = 1 := by norm_num

theorem printed_neutrino_splittings :
    ((8708 / 1000000 : ℝ)^2 - (970 / 1000000)^2 = 18722091 / 250000000000) ∧
    ((49604 / 1000000 : ℝ)^2 - (970 / 1000000)^2 = 614903979 / 250000000000) ∧
    ((49604 / 1000000 : ℝ)^2 - (8708 / 1000000)^2 = 4657671 / 1953125000) := by
  norm_num

theorem neutrino_splitting_index_identity (m1 m2 m3 : ℝ) :
    m3^2 - m1^2 = (m3^2 - m2^2) + (m2^2 - m1^2) := by ring

/-- Printed masses rounded to the nearest 10^-6 eV still put Delta m32^2
below the lower edge of the supplied 2024 PDG normal-ordering interval. -/
theorem rounded_neutrino_delta32_below_pdg (m2 m3 : ℝ)
    (h2 : |m2 - 8708 / 1000000| ≤ 1 / 2000000)
    (h3 : |m3 - 49604 / 1000000| ≤ 1 / 2000000) :
    m3^2 - m2^2 < (2455 - 28 : ℝ) / 1000000 := by
  obtain ⟨h2lo, h2hi⟩ := abs_le.mp h2
  obtain ⟨h3lo, h3hi⟩ := abs_le.mp h3
  have hm2 : 0 ≤ m2 := by linarith
  have hm3 : 0 ≤ m3 := by linarith
  have hu := mul_nonneg (show 0 ≤ 99209 / 2000000 - m3 by linarith)
    (show 0 ≤ 99209 / 2000000 + m3 by linarith)
  have hl := mul_nonneg (show 0 ≤ m2 - 17415 / 2000000 by linarith)
    (show 0 ≤ m2 + 17415 / 2000000 by linarith)
  nlinarith

theorem supplied_s9_spectrum_gap (k : ℕ) (hk : 1 ≤ k) :
    (21 : ℝ) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 6) := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem s9_multiplicity_centering (k : ℝ) :
    k*(k+1)*(k+3)*(k+4)^2*(k+5)*(k+7)*(k+8) =
      (k+4)^2*((k+4)^2-16)*((k+4)^2-9)*((k+4)^2-1) := by ring

theorem lowest_s9_multiplicity :
    ((1 : ℝ)*2*4*5^2*6*8*9/720) = 120 := by norm_num

theorem ambient_and_tangent_three_form_counts :
    Nat.choose 8 3 = 56 ∧ Nat.choose 7 3 = 35 ∧ Nat.choose 6 3 = 20 := by decide

end GaugeNeutrinoModeObstructions

#print axioms GaugeNeutrinoModeObstructions.norm_squared_hessian
#print axioms GaugeNeutrinoModeObstructions.norm_squared_hessian_apply
#print axioms GaugeNeutrinoModeObstructions.printed_neutrino_coefficient_lt
#print axioms GaugeNeutrinoModeObstructions.common_prefactor_forces_same_slope
#print axioms GaugeNeutrinoModeObstructions.printed_neutrino_prefactor_impossible
#print axioms GaugeNeutrinoModeObstructions.circle_fourier_derivative
#print axioms GaugeNeutrinoModeObstructions.circle_second_mode_not_first_eigenvalue
#print axioms GaugeNeutrinoModeObstructions.circle_all_modes_nonzero
#print axioms GaugeNeutrinoModeObstructions.imaginary_eigenvalue_has_nonzero_square
#print axioms GaugeNeutrinoModeObstructions.printed_neutrino_splittings
#print axioms GaugeNeutrinoModeObstructions.neutrino_splitting_index_identity
#print axioms GaugeNeutrinoModeObstructions.rounded_neutrino_delta32_below_pdg
#print axioms GaugeNeutrinoModeObstructions.supplied_s9_spectrum_gap
#print axioms GaugeNeutrinoModeObstructions.s9_multiplicity_centering
#print axioms GaugeNeutrinoModeObstructions.lowest_s9_multiplicity
#print axioms GaugeNeutrinoModeObstructions.ambient_and_tangent_three_form_counts

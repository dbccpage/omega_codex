import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugePrequantizationChecks

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugePrequantizationChecks.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-full-or-basic-shim-fence.
AuthorityEffect: None. Original sha256: 0be4593cf9adeeb74bc28deba5a8416888973ff3c577f908764ad43137273a42
-/

noncomputable section

/-!
PDF pp. 52-53: prequantization signs and the limits of the curvature inference.
The domain below is the full complex polynomial algebra in two variables,
not a finite matrix truncation. Partial derivatives are Mathlib derivations.
The commutator theorem quantifies over all polynomial observables and sections.

With omega = dq wedge dp, i_(X_f) omega = df and {f,g} = omega(X_f,X_g),
X_f(s) = -{f,s}. A supplied line connection has A = -(i*c/hbar)*p*dq.
Its curvature is (i*c/hbar)*dq wedge dp. The geometric interpretation is
written separately; this module checks its polynomial differential operators.
No Hilbert completion, operator self-adjoint domain, manifold bundle API,
polarization theorem, or general uncertainty theorem is claimed.
-/
namespace GaugePrequantizationChecks

open MvPolynomial

abbrev Poly := MvPolynomial (Fin 2) ℂ

def q : Poly := X 0
def p : Poly := X 1

def poisson (f g : Poly) : Poly :=
  pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

/-- k = i*hbar in the physical convention; c parametrizes the supplied curvature. -/
def prequantum (k c : ℂ) (f s : Poly) : Poly :=
  C k * poisson f s + (f - C c * p * pderiv 1 f) * s

theorem poisson_q_p : poisson q p = 1 := by simp [poisson, q, p]

theorem poisson_skew (f g : Poly) : poisson f g = -poisson g f := by
  unfold poisson
  ring

theorem poisson_leibniz (f g s : Poly) :
    poisson f (g * s) = poisson f g * s + g * poisson f s := by
  simp only [poisson, pderiv_mul]
  ring

theorem poisson_jacobi (f g s : Poly) :
    poisson f (poisson g s) - poisson g (poisson f s) = poisson (poisson f g) s := by
  simp only [poisson, map_sub, pderiv_mul, pderiv_comm (1 : Fin 2) (0 : Fin 2)]
  ring

theorem prequantum_add (k c : ℂ) (f s t : Poly) :
    prequantum k c f (s + t) = prequantum k c f s + prequantum k c f t := by
  simp only [prequantum, poisson, map_add]
  ring

theorem prequantum_scalar (k c z : ℂ) (f s : Poly) :
    prequantum k c f (C z * s) = C z * prequantum k c f s := by
  simp only [prequantum, poisson, pderiv_C_mul]
  ring

theorem prequantum_one (k c : ℂ) (s : Poly) : prequantum k c 1 s = s := by
  simp [prequantum, poisson]

theorem prequantum_q (k c : ℂ) (s : Poly) :
    prequantum k c q s = C k * pderiv 1 s + q * s := by
  simp [prequantum, poisson, q]

theorem prequantum_p (k c : ℂ) (s : Poly) :
    prequantum k c p s = -C k * pderiv 0 s + C (1 - c) * p * s := by
  simp [prequantum, poisson, p]
  ring_nf
  simp

theorem prequantum_commutator (k c : ℂ) (f g s : Poly) :
    prequantum k c f (prequantum k c g s) -
      prequantum k c g (prequantum k c f s) =
      C k * prequantum k c (poisson f g) s + C (k * (1 - c)) * poisson f g * s := by
  simp [prequantum, poisson, p, pderiv_comm (1 : Fin 2) (0 : Fin 2)]
  ring

theorem prequantum_dirac (k : ℂ) (f g s : Poly) :
    prequantum k 1 f (prequantum k 1 g s) -
      prequantum k 1 g (prequantum k 1 f s) =
      C k * prequantum k 1 (poisson f g) s := by
  simpa using prequantum_commutator k 1 f g s

theorem canonical_pair_commutator (k c : ℂ) (s : Poly) :
    prequantum k c q (prequantum k c p s) -
      prequantum k c p (prequantum k c q s) = C (k * (2 - c)) * s := by
  rw [prequantum_commutator, poisson_q_p, prequantum_one]
  rw [show (2 : ℂ) = 1 + 1 by ring]
  simp only [map_mul, map_sub, map_add, map_one]
  ring

theorem dirac_condition_iff (k c : ℂ) (hk : k ≠ 0) :
    (∀ f g s : Poly,
      prequantum k c f (prequantum k c g s) -
        prequantum k c g (prequantum k c f s) =
        C k * prequantum k c (poisson f g) s) ↔ c = 1 := by
  constructor
  · intro h
    have hqp := h q p 1
    rw [canonical_pair_commutator, poisson_q_p, prequantum_one] at hqp
    simp only [mul_one] at hqp
    have hc : k * (2 - c) = k := (C_injective (Fin 2) ℂ) hqp
    have : k * (1 - c) = 0 := by linear_combination hc
    have : 1 - c = 0 := (mul_eq_zero.mp this).resolve_left hk
    linear_combination -this
  · rintro rfl
    exact prequantum_dirac k

def nablaQ (h c : ℂ) (s : Poly) : Poly :=
  pderiv 0 s - C (Complex.I * c / h) * p * s

def nablaP (s : Poly) : Poly := pderiv 1 s

def nablaHamiltonian (h c : ℂ) (f s : Poly) : Poly :=
  pderiv 1 f * nablaQ h c s - pderiv 0 f * nablaP s

theorem connection_curvature (h c : ℂ) (s : Poly) :
    nablaQ h c (nablaP s) - nablaP (nablaQ h c s) = C (Complex.I * c / h) * s := by
  simp [nablaQ, nablaP, p, pderiv_comm (1 : Fin 2) (0 : Fin 2)]
  ring

theorem connection_to_prequantum (h c : ℂ) (hh : h ≠ 0) (f s : Poly) :
    -C (Complex.I * h) * nablaHamiltonian h c f s + f * s =
      prequantum (Complex.I * h) c f s := by
  have hi : (Complex.I * h) * (Complex.I * c / h) = -c := by
    field_simp
    simp
  simp only [nablaHamiltonian, nablaQ, nablaP, prequantum, poisson]
  have hp : C (Complex.I * h) * C (Complex.I * c / h) = (C (-c) : Poly) := by
    rw [← map_mul, hi]
  rw [map_neg] at hp
  linear_combination p * pderiv 1 f * s * hp

theorem flat_connection_curvature (h : ℂ) (s : Poly) :
    nablaQ h 0 (nablaP s) - nablaP (nablaQ h 0 s) = 0 := by
  simp [connection_curvature]

theorem polarized_position (k : ℂ) (s : Poly) (hs : pderiv 1 s = 0) :
    prequantum k 1 q s = q * s := by rw [prequantum_q, hs]; simp

theorem polarized_momentum (k : ℂ) (s : Poly) :
    prequantum k 1 p s = -C k * pderiv 0 s := by simp [prequantum_p]

theorem position_preserves_polarization (k : ℂ) (s : Poly) (hs : pderiv 1 s = 0) :
    pderiv 1 (prequantum k 1 q s) = 0 := by
  rw [polarized_position k s hs]
  simp [q, hs]

theorem momentum_preserves_polarization (k : ℂ) (s : Poly) (hs : pderiv 1 s = 0) :
    pderiv 1 (prequantum k 1 p s) = 0 := by
  rw [polarized_momentum]
  simp [pderiv_comm (1 : Fin 2) (0 : Fin 2), hs]

/- A separate finite-dimensional witness addresses the state quantifier, not
   the canonical commutation relation (which cannot hold in finite dimension). -/
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

def observableA : Two := !![1, 0; 0, -1]
def observableB : Two := !![0, 1; 1, 0]
def state : Fin 2 → ℂ := ![1, 0]

def expectation (M : Two) : ℂ :=
  ∑ i, star (state i) * (M.mulVec state) i

def variance (M : Two) : ℂ := expectation (M * M) - expectation M ^ 2

theorem observables_hermitian : observableA.IsHermitian ∧ observableB.IsHermitian := by
  constructor <;> apply Matrix.IsHermitian.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> norm_num [observableA, observableB]

theorem state_normalized : ∑ i, star (state i) * state i = 1 := by
  norm_num [state, Fin.sum_univ_two]

theorem nonzero_commutator : observableA * observableB - observableB * observableA ≠ 0 := by
  intro h
  have := congrArg (fun M : Two => M 0 1) h
  norm_num [observableA, observableB, Matrix.mul_apply, Fin.sum_univ_two] at this

theorem commutator_expectation_zero :
    expectation (observableA * observableB - observableB * observableA) = 0 := by
  norm_num [expectation, state, observableA, observableB, Matrix.mulVec,
    dotProduct, Matrix.mul_apply, Fin.sum_univ_two]

theorem variance_values : variance observableA = 0 ∧ variance observableB = 1 := by
  norm_num [variance, expectation, state, observableA, observableB, Matrix.mulVec,
    dotProduct, Matrix.mul_apply, Fin.sum_univ_two]

end GaugePrequantizationChecks

#print axioms GaugePrequantizationChecks.poisson_q_p
#print axioms GaugePrequantizationChecks.poisson_skew
#print axioms GaugePrequantizationChecks.poisson_leibniz
#print axioms GaugePrequantizationChecks.poisson_jacobi
#print axioms GaugePrequantizationChecks.prequantum_add
#print axioms GaugePrequantizationChecks.prequantum_scalar
#print axioms GaugePrequantizationChecks.prequantum_one
#print axioms GaugePrequantizationChecks.prequantum_q
#print axioms GaugePrequantizationChecks.prequantum_p
#print axioms GaugePrequantizationChecks.prequantum_commutator
#print axioms GaugePrequantizationChecks.prequantum_dirac
#print axioms GaugePrequantizationChecks.canonical_pair_commutator
#print axioms GaugePrequantizationChecks.dirac_condition_iff
#print axioms GaugePrequantizationChecks.connection_curvature
#print axioms GaugePrequantizationChecks.connection_to_prequantum
#print axioms GaugePrequantizationChecks.flat_connection_curvature
#print axioms GaugePrequantizationChecks.polarized_position
#print axioms GaugePrequantizationChecks.polarized_momentum
#print axioms GaugePrequantizationChecks.position_preserves_polarization
#print axioms GaugePrequantizationChecks.momentum_preserves_polarization
#print axioms GaugePrequantizationChecks.observables_hermitian
#print axioms GaugePrequantizationChecks.state_normalized
#print axioms GaugePrequantizationChecks.nonzero_commutator
#print axioms GaugePrequantizationChecks.commutator_expectation_zero
#print axioms GaugePrequantizationChecks.variance_values

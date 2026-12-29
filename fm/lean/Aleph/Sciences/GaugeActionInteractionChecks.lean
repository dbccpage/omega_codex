import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeActionInteractionChecks

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeActionInteractionChecks.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-full-or-basic-shim-fence.
AuthorityEffect: None. Original sha256: ccb856f89b4120d99c1536567c5d0120f71c63d3144b2fe270df48e83267fc0b
-/

/-!
Component algebra for Nielsen PDF (16)-(17), and a nonlinear-energy check.
The charged product below is exactly W+_mu W-_nu for
W+ = (a - i b)/sqrt(2), W- = (a + i b)/sqrt(2).
The theorems check local component identities and actual derivatives. The
written review supplies the smooth gauge-bundle, variation and integration
bridges. No Hopf-to-spacetime reduction or quantum model is asserted.
-/

noncomputable section
namespace GaugeActionInteractionChecks
open scoped BigOperators

theorem curvature_pair_expansion (d e c g : ℝ) :
    -(d - e + g * c)^2 / 4 =
      -(d - e)^2 / 4 - g / 2 * (d - e) * c - g^2 / 4 * c^2 := by ring

/-- Antisymmetry supplies the factor two in the cubic gluon contraction.
The arbitrary diagonal weights also allow Lorentzian contractions. -/
theorem antisymmetric_cross_sum {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (D C : ι → ι → ℝ) (hC : ∀ i j, C j i = -C i j) :
    (∑ i, ∑ j, w i * w j * (D i j - D j i) * C i j) =
      2 * ∑ i, ∑ j, w i * w j * D i j * C i j := by
  have h : (∑ i, ∑ j, w i * w j * D j i * C i j) =
      -(∑ i, ∑ j, w i * w j * D i j * C i j) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hC j i]
    ring
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [h]
  ring

def chargedPair (a b c d : ℝ) : ℂ :=
  ((a : ℂ) - Complex.I * b) * ((c : ℂ) + Complex.I * d) / 2

/-- Take r=sqrt(2). The normalization is explicit rather than absorbed
into a coupling or a field definition. -/
theorem charged_pair_normalization (a b c d : ℝ) (r : ℂ) (hr : r*r=2) :
    (((a : ℂ)-Complex.I*b)/r)*(((c : ℂ)+Complex.I*d)/r) =
      chargedPair a b c d := by
  rw [div_mul_div_comm, hr]
  rfl

theorem charged_pair_components (a b c d : ℝ) :
    chargedPair a b c d =
      ((a*c+b*d)/2 : ℝ) + Complex.I * ((a*d-b*c)/2 : ℝ) := by
  apply Complex.ext <;> simp [chargedPair, Complex.mul_re, Complex.mul_im] <;> ring

theorem charged_pair_conjugation (a b c d : ℝ) :
    star (chargedPair a b c d) = chargedPair c d a b := by
  apply Complex.ext <;> simp [chargedPair, Complex.mul_re, Complex.mul_im] <;> ring

/-- The per-pair symmetrization used below changes no contracted density.
Weights can be metric signs; this statement is not restricted to a
positive Euclidean metric. -/
theorem symmetrized_contraction {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (H : ι → ι → ℂ) :
    (∑ i, ∑ j, w i*w j*((H i j+H j i)/2)) =
      ∑ i, ∑ j, w i*w j*H i j := by
  have h : (∑ i, ∑ j, w i*w j*H j i) =
      ∑ i, ∑ j, w i*w j*H i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [h]
  ring

/-- One ordered index pair in the printed neutral-W-W cubic expression.
D a = d_nu a_mu and D' a = d_mu a_nu in this definition. -/
def cubicPair (a b c d n m da db _dc _dd dn : ℝ) : ℂ :=
  dn * (chargedPair a b c d - chargedPair c d a b) -
    m * (chargedPair a b da db - chargedPair da db a b) +
    n * (chargedPair c d da db - chargedPair da db c d)

/-- Symmetrize the ordered pair before contracting. This is the actual
three-colour curvature cross term, without a gauge-fixing assumption. -/
theorem weak_cubic_pair (a b c d n m da db dc dd dn dm g : ℝ) :
    -Complex.I * g / 2 *
      (cubicPair a b c d n m da db dc dd dn +
       cubicPair c d a b m n dc dd da db dm) =
    ((-g/2 * ((dc-da)*(b*m-d*n) + (dd-db)*(n*c-m*a) +
      (dm-dn)*(a*d-c*b))) : ℝ) := by
  apply Complex.ext <;>
    simp [cubicPair, chargedPair, Complex.mul_re, Complex.mul_im] <;>
    ring_nf <;> simp

/-- The two printed four-W contractions, with index exchange averaged.
Each chargedPair is one correctly normalized W+ W- product. -/
theorem four_w_pair (a b c d g : ℝ) :
    ((-g^2/4*(a*d-c*b)^2 : ℝ) : ℂ) =
    -g^2/2 * (chargedPair a b a b * chargedPair c d c d -
      (chargedPair a b c d ^ 2 + chargedPair c d a b ^ 2)/2) := by
  apply Complex.ext <;> simp [chargedPair, pow_two, Complex.mul_re, Complex.mul_im] <;>
    ring_nf <;> simp

/-- The printed N-N-W-W contractions, for any real neutral field N. -/
theorem neutral_four_pair (a b c d n m g : ℝ) :
    ((-g^2/4*((b*m-d*n)^2+(n*c-m*a)^2) : ℝ) : ℂ) =
    g^2/2 * (n*m*(chargedPair a b c d + chargedPair c d a b) -
      n^2*chargedPair c d c d - m^2*chargedPair a b a b) := by
  apply Complex.ext <;> simp [chargedPair, pow_two, Complex.mul_re, Complex.mul_im] <;>
    ring_nf <;> simp

theorem cubic_neutral_linear (a b c d da db dc dd : ℝ)
    (n m dn z t dz s cW : ℝ) :
    cubicPair a b c d (s*n+cW*z) (s*m+cW*t) da db dc dd (s*dn+cW*dz) =
      s*cubicPair a b c d n m da db dc dd dn +
      cW*cubicPair a b c d z t da db dc dd dz := by
  simp only [cubicPair, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- Splitting N=s*A+c*Z gives the mixed term together with its conjugate.
Here p,q,r are respectively the symmetrized charged cross product and the
two diagonal charged products. -/
theorem neutral_quartic_mixing (a b z t s c p q r : ℂ) :
    (s*a+c*z)*(s*b+c*t)*p - (s*a+c*z)^2*q - (s*b+c*t)^2*r =
      s^2*(a*b*p-a^2*q-b^2*r) + c^2*(z*t*p-z^2*q-t^2*r) +
      s*c*((a*t+z*b)*p-2*a*z*q-2*b*t*r) := by ring

def nonlinearDensity (lam x : ℝ) : ℝ := x^2 + lam*x^4

theorem nonlinear_density_nonnegative (lam x : ℝ) (h : 0 ≤ lam) :
    0 ≤ nonlinearDensity lam x := by
  dsimp [nonlinearDensity]
  positivity

theorem nonlinear_density_not_quadratic (lam : ℝ) (h : lam ≠ 0) :
    ¬∃ k : ℝ, ∀ x : ℝ, nonlinearDensity lam x = k*x^2 := by
  rintro ⟨k,hk⟩
  have h1 := hk 1
  have h2 := hk 2
  norm_num [nonlinearDensity] at h1 h2
  apply h
  linarith

theorem nonlinear_density_derivative (lam x : ℝ) :
    HasDerivAt (nonlinearDensity lam) (2*x+4*lam*x^3) x := by
  convert ((hasDerivAt_id x).pow 2).add
    (((hasDerivAt_id x).pow 4).const_mul lam) using 1
  · funext t
    rfl
  · simp
    ring

/-- If u=f' and v=f'', the Euler-Lagrange flux derivative depends on u,v
only. Integration by parts and the gauge-field realization are written
bridges, not hidden hypotheses claiming a formal variational theorem. -/
theorem nonlinear_flux_derivative (lam : ℝ) {u : ℝ → ℝ} {x v : ℝ}
    (hu : HasDerivAt u v x) :
    HasDerivAt (fun t => 2*u t+4*lam*(u t)^3)
      ((2+12*lam*(u x)^2)*v) x := by
  convert (hu.const_mul 2).add ((hu.pow 3).const_mul (4*lam)) using 1 <;> ring

theorem nonlinear_principal_coefficient_positive (lam u : ℝ) (h : 0 ≤ lam) :
    0 < 2+12*lam*u^2 := by positivity

end GaugeActionInteractionChecks

#print axioms GaugeActionInteractionChecks.curvature_pair_expansion
#print axioms GaugeActionInteractionChecks.antisymmetric_cross_sum
#print axioms GaugeActionInteractionChecks.charged_pair_normalization
#print axioms GaugeActionInteractionChecks.charged_pair_components
#print axioms GaugeActionInteractionChecks.charged_pair_conjugation
#print axioms GaugeActionInteractionChecks.symmetrized_contraction
#print axioms GaugeActionInteractionChecks.weak_cubic_pair
#print axioms GaugeActionInteractionChecks.four_w_pair
#print axioms GaugeActionInteractionChecks.neutral_four_pair
#print axioms GaugeActionInteractionChecks.cubic_neutral_linear
#print axioms GaugeActionInteractionChecks.neutral_quartic_mixing
#print axioms GaugeActionInteractionChecks.nonlinear_density_nonnegative
#print axioms GaugeActionInteractionChecks.nonlinear_density_not_quadratic
#print axioms GaugeActionInteractionChecks.nonlinear_density_derivative
#print axioms GaugeActionInteractionChecks.nonlinear_flux_derivative
#print axioms GaugeActionInteractionChecks.nonlinear_principal_coefficient_positive

/-
Bridge-external relocation into AlephExternal (AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Relativity/GaugeConnectionMetricChoices.lean at dbccpage/omega_codex pin abc966fa44fc3cbb13e1eb610407f4512f3e7779.
Statements preserved verbatim; Mathlib imports kept (this module is
Mathlib-bound and must NOT enter the Aleph aggregate). No forwarding
shim at the Sciences original (no-shims rule): deletion ledgered in
MIGRATION_LEDGER.md. Build fence: fm/lean lakefile has no Mathlib
require and AlephExternal is unrooted there; rooting proposal in
MIGRATION_LEDGER.md (additive lean_lib in the AlephMathlibBridge package).
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

noncomputable section

/-!
PDF p. 50, Definition 8: a fixed invariant metric does not make every
principal connection its orthogonal connection. This is a global coordinate
example, P = R x R -> R, with the additive group R translating the second
coordinate. We check the action, its derivative, the connection form and its
complement, and positive definite invariant bilinear metrics explicitly.

The pairing below is the Riemannian metric being supplied; it is not asserted
to be the inner product of the default product norm on R x R. Differentiability
uses the standard finite-dimensional coordinate calculus. We do not instantiate
a general principal-bundle/connection API, classify Hopf connections, or derive
a metric or connection from physical data.
-/
namespace GaugeConnectionMetricChoices

abbrev Point := ℝ × ℝ

def projection : Point →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ

def shift (t : ℝ) (p : Point) : Point := p + (0, t)

def omega (a : ℝ) : Point →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ + a • projection

def vertical : Submodule ℝ Point := LinearMap.ker projection.toLinearMap

def horizontal (a : ℝ) : Submodule ℝ Point := LinearMap.ker (omega a).toLinearMap

@[simp] theorem projection_apply (p : Point) : projection p = p.1 := rfl

@[simp] theorem omega_apply (a : ℝ) (v : Point) : omega a v = v.2 + a * v.1 := rfl

@[simp] theorem mem_vertical (v : Point) : v ∈ vertical ↔ v.1 = 0 := Iff.rfl

@[simp] theorem mem_horizontal (a : ℝ) (v : Point) :
    v ∈ horizontal a ↔ v.2 + a * v.1 = 0 := Iff.rfl

theorem action_identity (p : Point) : shift 0 p = p := by simp [shift]

theorem action_composition (s t : ℝ) (p : Point) :
    shift t (shift s p) = shift (s + t) p := by ext <;> simp [shift, add_assoc]

theorem action_free (t : ℝ) (p : Point) : shift t p = p ↔ t = 0 := by
  constructor
  · intro h
    have := congrArg Prod.snd h
    simpa [shift] using this
  · rintro rfl
    exact action_identity p

theorem projection_invariant (t : ℝ) (p : Point) :
    projection (shift t p) = projection p := by simp [shift]

theorem transitive_on_fibres (p q : Point) (h : projection p = projection q) :
    ∃! t : ℝ, shift t p = q := by
  refine ⟨q.2 - p.2, ?_, ?_⟩
  · ext
    · simpa [shift] using h
    · simp [shift]
  · intro t ht
    have h2 := congrArg Prod.snd ht
    simp only [shift, Prod.snd_add] at h2
    linarith

theorem action_smooth : ContDiff ℝ ⊤ (fun x : Point × ℝ => shift x.2 x.1) := by
  unfold shift
  fun_prop

theorem projection_smooth : ContDiff ℝ ⊤ projection := projection.contDiff

theorem projection_derivative (p : Point) : HasFDerivAt projection projection p :=
  projection.hasFDerivAt

theorem orbit_derivative (p : Point) :
    HasFDerivAt (fun t : ℝ => shift t p) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 := by
  exact (hasFDerivAt_prodMk_right (0 : ℝ) (0 : ℝ)).const_add p

theorem connection_field_smooth (a : ℝ) :
    ContDiff ℝ ⊤ (fun _ : Point => omega a) := contDiff_const

theorem action_derivative (t : ℝ) (p : Point) :
    HasFDerivAt (shift t) (ContinuousLinearMap.id ℝ Point) p := by
  exact (hasFDerivAt_id p).add_const (0, t)

theorem action_fderiv (t : ℝ) (p : Point) :
    fderiv ℝ (shift t) p = ContinuousLinearMap.id ℝ Point :=
  (action_derivative t p).fderiv

theorem vertical_reproduction (a b : ℝ) : omega a (0, b) = b := by simp

theorem connection_equivariance (a t : ℝ) (p v : Point) :
    omega a ((fderiv ℝ (shift t) p) v) = omega a v := by rw [action_fderiv]; rfl

theorem tangent_decomposition (a : ℝ) (v : Point) :
    (0, omega a v) + (v.1, -a * v.1) = v := by ext <;> simp

theorem connection_complement (a : ℝ) : IsCompl vertical (horizontal a) := by
  constructor
  · rw [disjoint_iff_inf_le]
    intro v hv
    have h1 : v.1 = 0 := hv.1
    have h2 : v.2 + a * v.1 = 0 := hv.2
    rw [Submodule.mem_bot]
    ext
    · exact h1
    · simpa [h1] using h2
  · rw [codisjoint_iff_le_sup]
    intro v _
    rw [← tangent_decomposition a v]
    apply Submodule.add_mem_sup
    · simp
    · simp

theorem different_connections (a b : ℝ) : horizontal a = horizontal b ↔ a = b := by
  constructor
  · intro h
    have hm : (1, -a) ∈ horizontal a := by simp
    rw [h] at hm
    simp only [mem_horizontal, mul_one] at hm
    linarith
  · rintro rfl
    rfl

def metric (a : ℝ) (v w : Point) : ℝ := v.1 * w.1 + omega a v * omega a w

theorem metric_symmetric (a : ℝ) (v w : Point) : metric a v w = metric a w v := by
  unfold metric
  ring

theorem metric_add_left (a : ℝ) (u v w : Point) :
    metric a (u + v) w = metric a u w + metric a v w := by
  simp [metric, omega_apply]
  ring

theorem metric_smul_left (a c : ℝ) (v w : Point) :
    metric a (c • v) w = c * metric a v w := by
  simp [metric, omega_apply]
  ring

theorem metric_add_right (a : ℝ) (u v w : Point) :
    metric a u (v + w) = metric a u v + metric a u w := by
  simp [metric, omega_apply]
  ring

theorem metric_smul_right (a c : ℝ) (v w : Point) :
    metric a v (c • w) = c * metric a v w := by
  simp [metric, omega_apply]
  ring

theorem metric_self_nonnegative (a : ℝ) (v : Point) : 0 ≤ metric a v v :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem metric_self_zero_iff (a : ℝ) (v : Point) : metric a v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h1 : v.1 = 0 := by
      have := mul_self_nonneg (omega a v)
      dsimp [metric] at h
      nlinarith [sq_nonneg v.1]
    have h2 : v.2 = 0 := by
      simp [metric, h1] at h
      exact h
    exact Prod.ext h1 h2
  · rintro rfl
    simp [metric]

theorem metric_positive_definite (a : ℝ) (v : Point) (hv : v ≠ 0) :
    0 < metric a v v := by
  have hn := metric_self_nonnegative a v
  have hz := (metric_self_zero_iff a v).not.mpr hv
  exact lt_of_le_of_ne hn (Ne.symm hz)

theorem metric_smooth (a : ℝ) :
    ContDiff ℝ ⊤ (fun x : Point × Point => metric a x.1 x.2) := by
  simp only [metric, omega_apply]
  fun_prop

theorem metric_invariant (a t : ℝ) (p v w : Point) :
    metric a ((fderiv ℝ (shift t) p) v) ((fderiv ℝ (shift t) p) w) =
      metric a v w := by rw [action_fderiv]; rfl

theorem fixed_euclidean_metric (v w : Point) :
    metric 0 v w = v.1 * w.1 + v.2 * w.2 := by simp [metric]

theorem fixed_metric_counterexample (a : ℝ) (ha : a ≠ 0) :
    (1, -a) ∈ horizontal a ∧ (0, 1) ∈ vertical ∧ metric 0 (1, -a) (0, 1) ≠ 0 := by
  simp [metric, ha]

theorem fixed_metric_orthogonal_iff (a : ℝ) :
    (∀ v ∈ horizontal a, ∀ w ∈ vertical, metric 0 v w = 0) ↔ a = 0 := by
  constructor
  · intro h
    have he := h (1, -a) (by simp) (0, 1) (by simp)
    simpa [metric] using he
  · rintro rfl v hv w hw
    simp only [mem_horizontal, zero_mul, add_zero] at hv
    simp only [mem_vertical] at hw
    simp [metric, hv, hw]

theorem adapted_metric_orthogonal (a : ℝ) (v : Point) :
    v ∈ horizontal a ↔ ∀ w ∈ vertical, metric a v w = 0 := by
  constructor
  · intro hv w hw
    have hv0 : omega a v = 0 := hv
    have hw0 : w.1 = 0 := hw
    simp [metric, hv0, hw0]
  · intro h
    have he := h (0, 1) (by simp)
    simpa [metric] using he

theorem metric_depends_on_connection (a b : ℝ) : metric a = metric b ↔ a = b := by
  constructor
  · intro h
    have he := congrFun (congrFun h (1, 0)) (0, 1)
    simpa [metric] using he
  · rintro rfl
    rfl

end GaugeConnectionMetricChoices

#print axioms GaugeConnectionMetricChoices.action_identity
#print axioms GaugeConnectionMetricChoices.action_composition
#print axioms GaugeConnectionMetricChoices.action_free
#print axioms GaugeConnectionMetricChoices.projection_invariant
#print axioms GaugeConnectionMetricChoices.transitive_on_fibres
#print axioms GaugeConnectionMetricChoices.action_smooth
#print axioms GaugeConnectionMetricChoices.projection_smooth
#print axioms GaugeConnectionMetricChoices.projection_derivative
#print axioms GaugeConnectionMetricChoices.orbit_derivative
#print axioms GaugeConnectionMetricChoices.connection_field_smooth
#print axioms GaugeConnectionMetricChoices.action_derivative
#print axioms GaugeConnectionMetricChoices.action_fderiv
#print axioms GaugeConnectionMetricChoices.vertical_reproduction
#print axioms GaugeConnectionMetricChoices.connection_equivariance
#print axioms GaugeConnectionMetricChoices.tangent_decomposition
#print axioms GaugeConnectionMetricChoices.connection_complement
#print axioms GaugeConnectionMetricChoices.different_connections
#print axioms GaugeConnectionMetricChoices.metric_symmetric
#print axioms GaugeConnectionMetricChoices.metric_add_left
#print axioms GaugeConnectionMetricChoices.metric_smul_left
#print axioms GaugeConnectionMetricChoices.metric_add_right
#print axioms GaugeConnectionMetricChoices.metric_smul_right
#print axioms GaugeConnectionMetricChoices.metric_self_nonnegative
#print axioms GaugeConnectionMetricChoices.metric_self_zero_iff
#print axioms GaugeConnectionMetricChoices.metric_positive_definite
#print axioms GaugeConnectionMetricChoices.metric_smooth
#print axioms GaugeConnectionMetricChoices.metric_invariant
#print axioms GaugeConnectionMetricChoices.fixed_euclidean_metric
#print axioms GaugeConnectionMetricChoices.fixed_metric_counterexample
#print axioms GaugeConnectionMetricChoices.fixed_metric_orthogonal_iff
#print axioms GaugeConnectionMetricChoices.adapted_metric_orthogonal
#print axioms GaugeConnectionMetricChoices.metric_depends_on_connection

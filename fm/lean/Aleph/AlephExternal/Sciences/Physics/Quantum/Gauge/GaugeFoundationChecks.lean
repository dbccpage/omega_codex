import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeFoundationChecks

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeFoundationChecks.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: 68138740cb6557e54cce1af902cb70e351f9aa9d31460ea7483650e256cbbd42
-/

/-!
Exact foundational witnesses for PDF pp. 13--29. These use Mathlib's
topological bundle, matrix Lie bracket, submodule, homotopy and derivative
definitions. The module does not implement principal connections, exterior
curvature, characteristic classes or a physical interpretation. The affine
matrix witness belongs to the two-dimensional affine subalgebra, not all
of gl(2). Written geometric bridges are recorded in foundation_review.md.
-/
noncomputable section
namespace GaugeFoundationChecks

attribute [local instance] LieRing.ofAssociativeRing

abbrev CircleTotal := Bundle.TotalSpace Circle (Bundle.Trivial ℝ Circle)

def circleSection (x : ℝ) : CircleTotal := ⟨x, 1⟩

theorem circle_bundle_has_global_chart :
    Nontrivial Circle ∧
      (Bundle.Trivial.trivialization ℝ Circle).baseSet = Set.univ ∧
      Nonempty (CircleTotal ≃ₜ ℝ × Circle) := by
  refine ⟨⟨⟨-1, 1, ?_⟩⟩, rfl, ⟨Bundle.Trivial.homeomorphProd ℝ Circle⟩⟩
  intro h
  have hc := congrArg (fun z : Circle => (z : ℂ)) h
  norm_num at hc

theorem circle_section_continuous : Continuous circleSection := by
  exact (Bundle.Trivial.homeomorphProd ℝ Circle).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

theorem circle_section_projects (x : ℝ) : (circleSection x).proj = x := rfl

/-- The right group action on a product fiber is free and transitive. -/
theorem product_fiber_unique_translation {G : Type*} [Group G] (g h : G) :
    ∃! k : G, g * k = h := by
  refine ⟨g⁻¹ * h, by simp, ?_⟩
  intro k hk
  calc
    k = g⁻¹ * (g * k) := by simp
    _ = g⁻¹ * h := by rw [hk]

abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def affineMatrix (a b : ℝ) : M := !![a, b; 0, 0]

theorem affine_matrix_lie (a b c d : ℝ) :
    ⁅affineMatrix a b, affineMatrix c d⁆ = affineMatrix 0 (a * d - c * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [affineMatrix, Ring.lie_def, mul_comm]

/-- All matrices in this actual Lie subalgebra have a zero lower row. -/
def affineAlgebra : LieSubalgebra ℝ M where
  carrier := {m | ∃ a b, m = affineMatrix a b}
  zero_mem' := ⟨0, 0, by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a + c, b + d, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [affineMatrix]
  smul_mem' := by
    rintro r _ ⟨a, b, rfl⟩
    refine ⟨r * a, r * b, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [affineMatrix]
  lie_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨0, a * d - c * b, affine_matrix_lie a b c d⟩

def diagGenerator : M := affineMatrix 1 0
def shearGenerator : M := affineMatrix 0 1

theorem affine_members_decompose {m : M} (hm : m ∈ affineAlgebra) :
    ∃ a b : ℝ, m = a • diagGenerator + b • shearGenerator := by
  obtain ⟨a, b, rfl⟩ := hm
  refine ⟨a, b, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [affineMatrix, diagGenerator, shearGenerator]

theorem affine_sector_spans_disjoint :
    Disjoint (Submodule.span ℝ {diagGenerator})
      (Submodule.span ℝ {shearGenerator}) := by
  rw [Submodule.disjoint_def]
  intro m hm hn
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hn
  have heq := ha.trans hb.symm
  have h00 := congrArg (fun n : M => n 0 0) heq
  have hz : a = 0 := by
    simpa [diagGenerator, shearGenerator, affineMatrix] using h00
  simpa [hz] using ha.symm

theorem affine_cross_bracket_nonzero :
    ⁅diagGenerator, shearGenerator⁆ = shearGenerator ∧ shearGenerator ≠ 0 := by
  constructor
  · simpa [diagGenerator, shearGenerator] using affine_matrix_lie 1 0 0 1
  · intro h
    have h01 := congrArg (fun m : M => m 0 1) h
    norm_num [shearGenerator, affineMatrix] at h01

theorem each_affine_sector_commutes (a b : ℝ) :
    ⁅affineMatrix a 0, affineMatrix b 0⁆ = 0 ∧
      ⁅affineMatrix 0 a, affineMatrix 0 b⁆ = 0 := by
  constructor <;> rw [affine_matrix_lie] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [affineMatrix]

/-- Noncommuting sectors do not force every selected cross term to be nonzero. -/
theorem zero_second_sector_has_zero_cross_bracket :
    ⁅diagGenerator, (0 : M)⁆ = 0 := lie_zero _

/-- Commuting summands may overlap: take both sectors to be the real line. -/
theorem commuting_sectors_need_not_be_disjoint :
    (∀ a b : ℝ, ⁅a, b⁆ = 0) ∧
      ¬ Disjoint (⊤ : Submodule ℝ ℝ) ⊤ := by
  constructor
  · intro a b
    simp [Ring.lie_def, mul_comm]
  · intro h
    have hz : (1 : ℝ) = 0 := Submodule.disjoint_def.mp h 1 (by simp) (by simp)
    norm_num at hz

/-- Component transition functions retain the given cocycle equations. -/
theorem product_cocycle_splits {I G H : Type*} [Group G] [Group H]
    (c : I → I → G × H)
    (hc : ∀ i j k, c i j * c j k = c i k) :
    (∀ i j k, (c i j).1 * (c j k).1 = (c i k).1) ∧
      (∀ i j k, (c i j).2 * (c j k).2 = (c i k).2) := by
  exact ⟨fun i j k => congrArg Prod.fst (hc i j k),
    fun i j k => congrArg Prod.snd (hc i j k)⟩

def constantToIdentity :
    ContinuousMap.Homotopy (ContinuousMap.const ℝ (0 : ℝ))
      (ContinuousMap.id ℝ) where
  toFun p := (p.1 : ℝ) * p.2
  continuous_toFun := by fun_prop
  map_zero_left := by simp
  map_one_left := by simp

theorem distinct_maps_are_homotopic :
    ContinuousMap.Homotopic (ContinuousMap.const ℝ (0 : ℝ)) (ContinuousMap.id ℝ) ∧
      ContinuousMap.const ℝ (0 : ℝ) ≠ ContinuousMap.id ℝ := by
  refine ⟨⟨constantToIdentity⟩, ?_⟩
  intro h
  have h1 := congrArg (fun f : ContinuousMap ℝ ℝ => f 1) h
  norm_num at h1

/-- Scalar local coefficient of d + c dt on a real line bundle. -/
def lineDerivative (c : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := deriv f x + c * f x

theorem line_derivative_zero (c x : ℝ) : lineDerivative c (fun _ => 0) x = 0 := by
  simp [lineDerivative]

theorem line_derivative_one (c x : ℝ) : lineDerivative c (fun _ => 1) x = c := by
  simp [lineDerivative]

theorem line_derivatives_distinct {c d : ℝ} (h : c ≠ d) :
    lineDerivative c ≠ lineDerivative d := by
  intro heq
  apply h
  have h1 := congrArg (fun D => D (fun _ : ℝ => (1 : ℝ)) 0) heq
  simpa [lineDerivative] using h1

theorem line_derivative_add (c x : ℝ) (f g : ℝ → ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lineDerivative c (fun y => f y + g y) x =
      lineDerivative c f x + lineDerivative c g x := by
  simp only [lineDerivative, deriv_fun_add hf hg]
  ring

theorem line_derivative_leibniz (c x : ℝ) (f g : ℝ → ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lineDerivative c (fun y => f y * g y) x =
      deriv f x * g x + f x * lineDerivative c g x := by
  simp only [lineDerivative, deriv_fun_mul hf hg]
  ring

#print axioms circle_bundle_has_global_chart
#print axioms circle_section_continuous
#print axioms circle_section_projects
#print axioms product_fiber_unique_translation
#print axioms affine_matrix_lie
#print axioms affineAlgebra
#print axioms affine_members_decompose
#print axioms affine_sector_spans_disjoint
#print axioms affine_cross_bracket_nonzero
#print axioms each_affine_sector_commutes
#print axioms zero_second_sector_has_zero_cross_bracket
#print axioms commuting_sectors_need_not_be_disjoint
#print axioms product_cocycle_splits
#print axioms constantToIdentity
#print axioms distinct_maps_are_homotopic
#print axioms line_derivative_zero
#print axioms line_derivative_one
#print axioms line_derivatives_distinct
#print axioms line_derivative_add
#print axioms line_derivative_leibniz

end GaugeFoundationChecks

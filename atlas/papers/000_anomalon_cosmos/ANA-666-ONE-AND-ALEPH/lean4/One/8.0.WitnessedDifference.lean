import Init
import One.«1.0.Core»

set_option autoImplicit false

/-!
# Aleph.Models.WitnessedDifference — Primitive Difference, Finite Coboundary & Fiberwise Descent

AuthorityEffect: None. GenesisEffect: None.

Merged from `ANA-004-WDP/lean4/WitnessedDifference/{Difference,Descent}.lean`
with the minimal `AddMonoid` / `AddCommGroup` dependency from
`WitnessedDifference/Core.lean`, and bridged to `One.Kernel.{O, FiberConstant, Factors}`.
-/

namespace Aleph.Models.WitnessedDifference

/-! ## Minimal Additive Group Interface (from `WitnessedDifference.Core`) -/

class AddMonoid (α : Type _) extends Add α, Zero α where
  add_assoc : ∀ a b c : α, a + b + c = a + (b + c)
  zero_add : ∀ a : α, 0 + a = a
  add_zero : ∀ a : α, a + 0 = a

class AddCommGroup (α : Type _) extends AddMonoid α, Sub α, Neg α where
  add_comm : ∀ a b : α, a + b = b + a
  sub_eq_add_neg : ∀ a b : α, a - b = a + -b
  add_neg_cancel : ∀ a : α, a + -a = 0
  sub_self : ∀ a : α, a - a = 0
  telescope : ∀ a b c : α, (b - a) + (c - b) = c - a
  triangle_zero : ∀ a b c : α, (c - b) - (c - a) + (b - a) = 0

/-! ## 1. Primitive Difference and Typed Finite Coboundary Identity (`Difference.lean`) -/

structure PrimitiveDifference (α : Type _) where
  left : α
  right : α
  apart : left ≠ right

namespace PrimitiveDifference

def parity {α : Type _} [DecidableEq α]
    (d : PrimitiveDifference α) (x : α) : Option Bool :=
  if x = d.left then some false
  else if x = d.right then some true
  else none

@[simp] theorem parity_left {α : Type _} [DecidableEq α]
    (d : PrimitiveDifference α) : d.parity d.left = some false := by
  simp [parity]

@[simp] theorem parity_right {α : Type _} [DecidableEq α]
    (d : PrimitiveDifference α) : d.parity d.right = some true := by
  simp [parity, d.apart.symm]

theorem parity_separates_marks {α : Type _} [DecidableEq α]
    (d : PrimitiveDifference α) :
    d.parity d.left ≠ d.parity d.right := by
  simp

end PrimitiveDifference

namespace Cochain

def d0 {Vertex A : Type _} [Sub A]
    (f : Vertex → A) (a b : Vertex) : A :=
  f b - f a

def d1 {Vertex A : Type _} [Add A] [Sub A]
    (edge : Vertex → Vertex → A) (a b c : Vertex) : A :=
  edge b c - edge a c + edge a b

theorem triangle_d1_d0
    {Vertex A : Type _} [AddCommGroup A]
    (f : Vertex → A) (a b c : Vertex) :
    d1 (d0 f) a b c = 0 := by
  simp only [d1, d0]
  exact AddCommGroup.triangle_zero (f a) (f b) (f c)

end Cochain

/-! ## 2. Fiberwise Descent & Retraction Defect (`Descent.lean`) -/

namespace Descent

def FiberConstant
    {State Presentation Output : Type _}
    (present : State → Presentation) (target : State → Output) : Prop :=
  ∀ ⦃left right : State⦄,
    present left = present right → target left = target right

abbrev FactorsThrough
    {State Presentation Output : Type _}
    (present : State → Presentation) (target : State → Output) : Prop :=
  One.Kernel.Factors present target

theorem fiberConstant_iff_kernel
    {State Presentation Output : Type _}
    (present : State → Presentation) (target : State → Output) :
    FiberConstant present target ↔ One.Kernel.FiberConstant present target :=
  ⟨fun h _ _ hab => h hab, fun h _ _ hab => h _ _ hab⟩

theorem function_descends_iff_fiber_constant
    {State Presentation Output : Type _}
    (present : State → Presentation) (target : State → Output)
    (hsurjective : Function.Surjective present) :
    FactorsThrough present target ↔ FiberConstant present target := by
  constructor
  · rintro ⟨descended, hagree⟩ left right hsame
    rw [← hagree left, ← hagree right, hsame]
  · intro hfiber
    let preimage (value : Presentation) : State :=
      Classical.choose (hsurjective value)
    have hpreimage (value : Presentation) : present (preimage value) = value :=
      Classical.choose_spec (hsurjective value)
    refine ⟨fun value => target (preimage value), ?_⟩
    intro state
    exact hfiber (hpreimage (present state))

section PresentationObstruction

variable {State Presentation Output : Type _}

/-- An empty `One.Kernel.O` obstruction predicate is fiber constancy. -/
theorem obstruction_empty_iff_fiber_constant
    (present : State → Presentation) (target : State → Output) :
    (¬ ∃ x y, One.Kernel.O present target x y) ↔
      FiberConstant present target := by
  constructor
  · intro hempty left right hsame
    exact Classical.byContradiction fun hne => hempty ⟨left, right, hsame, hne⟩
  · rintro hfiber ⟨x, y, hsame, hne⟩
    exact hne (hfiber hsame)

/-- The obstruction set of pairs with equal presentation and unequal target is
empty exactly when the target factors through the surjective presentation. -/
theorem obstruction_empty_iff_factors
    (present : State → Presentation) (target : State → Output)
    (hsurjective : Function.Surjective present) :
    (¬ ∃ x y, One.Kernel.O present target x y) ↔
      FactorsThrough present target := by
  rw [obstruction_empty_iff_fiber_constant,
    function_descends_iff_fiber_constant present target hsurjective]

/-- A factor through a surjective presentation is unique. -/
theorem factor_unique_of_surjective
    (present : State → Presentation) (target : State → Output)
    (hsurjective : Function.Surjective present)
    (first second : Presentation → Output)
    (hfirst : ∀ state, first (present state) = target state)
    (hsecond : ∀ state, second (present state) = target state) :
    first = second := by
  funext value
  obtain ⟨state, rfl⟩ := hsurjective value
  rw [hfirst state, hsecond state]

/-- For a section `i` of the presentation (`q ∘ i = id`), the target equals
`F ∘ i ∘ q` exactly when the obstruction set is empty. -/
theorem section_factorization_iff
    (present : State → Presentation) (target : State → Output)
    (sect : Presentation → State)
    (hsection : ∀ value, present (sect value) = value) :
    target = target ∘ sect ∘ present ↔
      ¬ ∃ x y, One.Kernel.O present target x y := by
  rw [obstruction_empty_iff_fiber_constant]
  constructor
  · intro heq left right hsame
    have hleft := congrFun heq left
    have hright := congrFun heq right
    simp only [Function.comp] at hleft hright
    rw [hleft, hright, hsame]
  · intro hfiber
    funext state
    simp only [Function.comp]
    exact (hfiber (hsection (present state))).symm

/-- If the target equals `F ∘ i ∘ q` for one section `i`, the equality holds
for every section. -/
theorem section_factorization_all_sections
    (present : State → Presentation) (target : State → Output)
    (sect : Presentation → State)
    (hsection : ∀ value, present (sect value) = value)
    (heq : target = target ∘ sect ∘ present) :
    ∀ other : Presentation → State,
      (∀ value, present (other value) = value) →
        target = target ∘ other ∘ present := by
  intro other hother
  have hempty := (section_factorization_iff present target sect hsection).mp heq
  exact (section_factorization_iff present target other hother).mpr hempty

/-- The presentation-descent signature for a surjective presentation `q` and
a target `F`. -/
theorem presentation_descent_signature
    (present : State → Presentation) (target : State → Output)
    (hsurjective : Function.Surjective present) :
    ((¬ ∃ x y, One.Kernel.O present target x y) ↔
        FactorsThrough present target)
      ∧ (∀ first second : Presentation → Output,
          (∀ state, first (present state) = target state) →
          (∀ state, second (present state) = target state) →
            first = second)
      ∧ (∀ sect : Presentation → State,
          (∀ value, present (sect value) = value) →
            (target = target ∘ sect ∘ present ↔
              ¬ ∃ x y, One.Kernel.O present target x y))
      ∧ ((¬ ∃ x y, One.Kernel.O present target x y) →
          ∀ sect : Presentation → State,
            (∀ value, present (sect value) = value) →
              target = target ∘ sect ∘ present) := by
  refine ⟨obstruction_empty_iff_factors present target hsurjective,
    factor_unique_of_surjective present target hsurjective,
    fun sect hsection => section_factorization_iff present target sect hsection,
    ?_⟩
  intro hempty sect hsection
  exact (section_factorization_iff present target sect hsection).mpr hempty

end PresentationObstruction

section RetractionDefect

variable {C D : Type _}

/-- The retraction defect `ε = 1 - i ∘ r`, pointwise. -/
def retractionDefect [Sub C] (incl : D → C) (retr : C → D) (x : C) : C :=
  x - incl (retr x)

/-- The retraction defect commutes with the differential. -/
theorem retraction_defect_commutes [Sub C]
    (d : C → C) (dD : D → D) (incl : D → C) (retr : C → D)
    (d_sub : ∀ x y, d (x - y) = d x - d y)
    (d_incl : ∀ z, d (incl z) = incl (dD z))
    (dD_retr : ∀ x, dD (retr x) = retr (d x))
    (x : C) :
    d (x - incl (retr x)) = d x - incl (retr (d x)) := by
  rw [d_sub, d_incl, dD_retr]

/-- The function form of `retraction_defect_commutes`: `d ∘ ε = ε ∘ d`. -/
theorem retraction_defect_comp_eq [Sub C]
    (d : C → C) (dD : D → D) (incl : D → C) (retr : C → D)
    (d_sub : ∀ x y, d (x - y) = d x - d y)
    (d_incl : ∀ z, d (incl z) = incl (dD z))
    (dD_retr : ∀ x, dD (retr x) = retr (d x)) :
    d ∘ retractionDefect incl retr = retractionDefect incl retr ∘ d := by
  funext x
  exact retraction_defect_commutes d dD incl retr d_sub d_incl dD_retr x

/-- When `r ∘ i` is the identity, `i ∘ r` is idempotent. -/
theorem ir_idempotent (incl : D → C) (retr : C → D)
    (hretract : ∀ z, retr (incl z) = z) :
    (incl ∘ retr) ∘ (incl ∘ retr) = incl ∘ retr := by
  funext x
  simp only [Function.comp, hretract]

end RetractionDefect

end Descent

end Aleph.Models.WitnessedDifference

#print axioms Aleph.Models.WitnessedDifference.PrimitiveDifference.parity_left
#print axioms Aleph.Models.WitnessedDifference.PrimitiveDifference.parity_right
#print axioms Aleph.Models.WitnessedDifference.PrimitiveDifference.parity_separates_marks
#print axioms Aleph.Models.WitnessedDifference.Cochain.triangle_d1_d0
#print axioms Aleph.Models.WitnessedDifference.Descent.fiberConstant_iff_kernel
#print axioms Aleph.Models.WitnessedDifference.Descent.function_descends_iff_fiber_constant
#print axioms Aleph.Models.WitnessedDifference.Descent.obstruction_empty_iff_fiber_constant
#print axioms Aleph.Models.WitnessedDifference.Descent.obstruction_empty_iff_factors
#print axioms Aleph.Models.WitnessedDifference.Descent.factor_unique_of_surjective
#print axioms Aleph.Models.WitnessedDifference.Descent.section_factorization_iff
#print axioms Aleph.Models.WitnessedDifference.Descent.section_factorization_all_sections
#print axioms Aleph.Models.WitnessedDifference.Descent.presentation_descent_signature
#print axioms Aleph.Models.WitnessedDifference.Descent.retraction_defect_commutes
#print axioms Aleph.Models.WitnessedDifference.Descent.retraction_defect_comp_eq
#print axioms Aleph.Models.WitnessedDifference.Descent.ir_idempotent

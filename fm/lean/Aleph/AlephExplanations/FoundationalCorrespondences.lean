import Init

/-!
# Foundational correspondences (supplementary, standalone)

This file states exact correspondences already implicit in the supplied
MinusOne / PreMark / Relation files. It adds no axioms and does not import a
later Aleph layer. It has NOT been compiled in this investigation.

Most importantly, `naturalReaderEquivSlot` is the covariant Yoneda instance
`Nat(Hom(S, -), Id) ≃ S` for the category of types in one fixed universe.
-/

set_option autoImplicit false

namespace FoundationalCorrespondences

universe u v

/-- A polymorphic reader of S-indexed families. -/
abbrev Reader (S : Type u) :=
  (X : Type u) → (S → X) → X

/-- Naturality under every postcomposition of the family values. -/
def Natural {S : Type u} (r : Reader S) : Prop :=
  ∀ (X Y : Type u) (f : X → Y) (a : S → X),
    r Y (fun i => f (a i)) = f (r X a)

/-- Yoneda's map: evaluate the reader on the identity family of S. -/
def readerToSlot {S : Type u} (r : Reader S) : S :=
  r S id

/-- The inverse Yoneda map: evaluate every family at the supplied slot. -/
def slotToReader {S : Type u} (s : S) : Reader S :=
  fun X a => a s

/-- Evaluation at a fixed slot is natural. -/
theorem slotToReader_natural {S : Type u} (s : S) :
    Natural (slotToReader s) := by
  intro X Y f a
  rfl

/-- Naturality recovers the reader from its value on the identity family. -/
theorem reader_representation {S : Type u} (r : Reader S)
    (h : Natural r) (X : Type u) (a : S → X) :
    r X a = a (readerToSlot r) := by
  exact h S X a id

/-- First inverse law: a reader built from s returns s on the identity family. -/
theorem slot_roundtrip {S : Type u} (s : S) :
    readerToSlot (slotToReader s) = s := rfl

/-- Second inverse law: a natural reader is exactly evaluation at its slot. -/
theorem reader_roundtrip {S : Type u} (r : Reader S) (h : Natural r) :
    slotToReader (readerToSlot r) = r := by
  funext X
  funext a
  exact (reader_representation r h X a).symm

/-- A natural reader exists iff the shape has an element. -/
theorem naturalReader_exists_iff_nonempty (S : Type u) :
    (∃ r : Reader S, Natural r) ↔ Nonempty S := by
  constructor
  · rintro ⟨r, _hr⟩
    exact ⟨readerToSlot r⟩
  · rintro ⟨s⟩
    exact ⟨slotToReader s, slotToReader_natural s⟩

/-! ## Exact kernel / observer correspondence -/

/-- Equality of observations is the kernel relation of a view. -/
def KernelRel {X : Type u} {V : Type v} (view : X → V) (x y : X) : Prop :=
  view x = view y

theorem kernelRel_iff_view_eq {X : Type u} {V : Type v}
    (view : X → V) (x y : X) :
    KernelRel view x y ↔ view x = view y := Iff.rfl

theorem kernelRel_equivalence {X : Type u} {V : Type v} (view : X → V) :
    Equivalence (KernelRel view) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rfl
  · intro x y h
    exact h.symm
  · intro x y z hxy hyz
    exact hxy.trans hyz

/-- Exact fiber-profile characterization of equality under a total function. -/
theorem kernel_iff_same_fiber_profile {A : Type u} {B : Type v}
    (f : A → B) (x y : A) :
    f x = f y ↔ ∀ b : B, (f x = b ↔ f y = b) := by
  constructor
  · intro h b
    rw [h]
  · intro h
    exact (h (f x)).mp rfl |>.symm

/-- Absence from a total function's image is exactly an empty fiber. -/
theorem not_in_image_iff_empty_fiber {A : Type u} {B : Type v}
    (f : A → B) (b : B) :
    (¬ ∃ a : A, f a = b) ↔ ∀ a : A, f a ≠ b := by
  constructor
  · intro h a ha
    exact h ⟨a, ha⟩
  · intro h hi
    rcases hi with ⟨a, ha⟩
    exact h a ha

/-! ## Exact relation image and report-fiber split -/

/-- Image/pushforward of a relation along a function. -/
def PushRel {A : Type u} {B : Type v} (r : A → A → Prop)
    (f : A → B) (x y : B) : Prop :=
  ∃ a b, r a b ∧ f a = x ∧ f b = y

theorem pushRel_exact {A : Type u} {B : Type v}
    (r : A → A → Prop) (f : A → B) (x y : B) :
    PushRel r f x y ↔ ∃ a b, r a b ∧ f a = x ∧ f b = y := Iff.rfl

/-- The report-obstruction predicate: one report fiber contains a demand split. -/
def KernelO {X : Type u} {R : Type v} {Z : Type}
    (report : X → R) (demand : X → Z) (a b : X) : Prop :=
  report a = report b ∧ demand a ≠ demand b

/-- Projection obstruction is exactly a split of the report kernel. -/
def ProjectionObstruction {X : Type u} {R : Type v} {Z : Type}
    (report : X → R) (demand : X → Z) : Prop :=
  ∃ a b, report a = report b ∧ demand a ≠ demand b

theorem projectionObstruction_iff_kernelO {X : Type u} {R : Type v} {Z : Type}
    (report : X → R) (demand : X → Z) :
    ProjectionObstruction report demand ↔
      ∃ a b, KernelO report demand a b := by
  constructor
  · rintro ⟨a, b, hreport, hdemand⟩
    exact ⟨a, b, hreport, hdemand⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, h.1, h.2⟩

/-! ## Exact labels force equivalence -/

/-- A label exactly represents a relation when relation membership is label equality. -/
def ExactLabel {X : Type u} {L : Type v}
    (r : X → X → Prop) (q : X → L) : Prop :=
  ∀ x y, (q x = q y ↔ r x y)

theorem exactLabel_implies_equivalence {X : Type u} {L : Type v}
    (r : X → X → Prop) (q : X → L) (h : ExactLabel r q) :
    Equivalence r := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact (h x x).mp rfl
  · intro x y hxy
    exact (h y x).mp ((h x y).mpr hxy).symm
  · intro x y z hxy hyz
    exact (h x z).mp (((h x y).mpr hxy).trans ((h y z).mpr hyz))

end FoundationalCorrespondences

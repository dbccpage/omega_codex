import Aleph.«0.0.2.3.0.PrimDiff»
import Aleph.«0.0.2.3.1.PrimitiveCore»
import Aleph.«0.0.2.3.3.DerivationBasic»
import Aleph.«0.0.2.3.2.DiffInterface»

/-!
# Aleph.«0.0.2.4.0.RelationFoundations»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/RelationFoundations.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-!
# First formal slice of the Cosmos

The import-depth examples refer to the historical derivation catalog. This module
uses its witnessed relation, cotransitivity law and deduplicating list insertion
directly. Its observer record keeps the original Cosmos constructor and fields.
The zero relation and kernel examples use the archived observer laws through a
field-by-field conversion. The terms of the formal results begin at a supplied
carrier and relation.
-/

namespace Eschaton

/-! ## Schedule -/

inductive Opened where
  | primDiff
  | basic
  | diffInterface
  | primitiveCore
  deriving DecidableEq, Repr

/-- Import depth of the four opened files. Depth 0 is an import root.
`PrimitiveCore` is at depth 1 because its only recorded import is `PrimDiff`. -/
def importDepth : Opened → Nat
  | .primDiff => 0
  | .basic => 0
  | .diffInterface => 0
  | .primitiveCore => 1

theorem primitiveCore_after_primDiff :
    importDepth .primDiff < importDepth .primitiveCore := by decide

theorem basic_same_depth_as_primDiff :
    importDepth .basic = importDepth .primDiff := by decide

theorem diffInterface_same_depth_as_primDiff :
    importDepth .diffInterface = importDepth .primDiff := by decide

/-! ## From PrimDiff

A witnessed pair and inequality of its endpoints are separate.
Irreflexivity is what joins them. -/

def Irrefl {α : Type} (r : α → α → Prop) : Prop :=
  PrimDiff.Irrefl r

theorem irrefl_witness_ne {α : Type} {r : α → α → Prop} (hi : Irrefl r)
    {a b : α} (h : r a b) : a ≠ b :=
  PrimDiff.irrefl_witness_ne hi h

/-- A one-point carrier can carry a self-relation. Irreflexivity is not supplied. -/
theorem selfdiff_consistent :
    ∃ r : Unit → Unit → Prop, r () () :=
  PrimDiff.selfdiff_consistent

/-- Inequality in the metatheory can hold while the relation asserts nothing. -/
theorem meta_diff_without_assertion :
    ∃ r : Bool → Bool → Prop, ¬ r false true ∧ false ≠ true :=
  PrimDiff.meta_diff_without_assertion

theorem no_witness_on_subsingleton {α : Type} [Subsingleton α]
    {r : α → α → Prop} (hi : Irrefl r) (a b : α) : ¬ r a b :=
  PrimDiff.no_witness_on_subsingleton hi a b

/-! ## From PrimitiveCore

Cotransitivity is a further law. On a two-point carrier, irreflexivity
already yields it. On three points, one edge does not. -/

def Cotrans {α : Type} (r : α → α → Prop) : Prop :=
  PrimitiveCore.Cotrans r

def Sym {α : Type} (r : α → α → Prop) : α → α → Prop :=
  PrimDiff.Sym r

theorem cotrans_on_bool {r : Bool → Bool → Prop} (hi : Irrefl r) : Cotrans r :=
  PrimitiveCore.cotrans_auto_on_two r hi

/-- One directed edge on `{0,1,2}`, with `2` unused. -/
def edge3 : Fin 3 → Fin 3 → Prop := fun x y => x = 0 ∧ y = 1

theorem edge3_irrefl : Irrefl edge3 := by
  intro x hx
  exact absurd (hx.1.symm.trans hx.2) (by decide)

theorem edge3_witness : edge3 0 1 := ⟨rfl, rfl⟩

theorem edge3_not_cotrans : ¬ Cotrans edge3 := by
  intro h
  cases h 0 1 edge3_witness 2 with
  | inl hl => exact absurd hl.2 (by decide)
  | inr hr => exact absurd hr.1 (by decide)

/-- The same edge and its reverse. The third point is still unresolved. -/
def edge3Sym : Fin 3 → Fin 3 → Prop := Sym edge3

theorem edge3Sym_irrefl : Irrefl edge3Sym := by
  intro x hx
  exact edge3_irrefl x (hx.elim id id)

theorem edge3Sym_symm : ∀ x y, edge3Sym x y → edge3Sym y x := by
  intro _ _ h
  cases h with
  | inl h => exact Or.inr h
  | inr h => exact Or.inl h

theorem edge3Sym_not_cotrans : ¬ Cotrans edge3Sym := by
  intro h
  cases h 0 1 (Or.inl edge3_witness) 2 with
  | inl hl =>
      cases hl with
      | inl hl => exact absurd hl.2 (by decide)
      | inr hl => exact absurd hl.1 (by decide)
  | inr hr =>
      cases hr with
      | inl hr => exact absurd hr.1 (by decide)
      | inr hr => exact absurd hr.1 (by decide)

/-- The missing comparisons do not identify `2` with either end. -/
theorem bystander_unresolved :
    edge3 0 1 ∧ ¬ edge3 0 2 ∧ ¬ edge3 2 1 ∧
      (0 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 1 := by
  refine ⟨edge3_witness, ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd h.2 (by decide)
  · intro h
    exact absurd h.1 (by decide)
  · decide
  · decide

/-! ## From Basic

Re-recording an element that is already present leaves the list fixed.
The regime, contexts, and collapse relation are the next piece of `Basic`. -/

def insertNew {α : Type} [DecidableEq α] (l : List α) (a : α) : List α :=
  Derivation.insertNew l a

theorem insertNew_of_mem {α : Type} [DecidableEq α] {l : List α} {a : α}
    (h : a ∈ l) : insertNew l a = l :=
  Derivation.insertNew_of_mem h

theorem insertNew_of_not_mem {α : Type} [DecidableEq α] {l : List α} {a : α}
    (h : a ∉ l) : insertNew l a = l ++ [a] :=
  Derivation.insertNew_of_not_mem h

theorem mem_insertNew {α : Type} [DecidableEq α] {l : List α} {a x : α} :
    x ∈ insertNew l a ↔ x ∈ l ∨ x = a :=
  Derivation.mem_insertNew

theorem insertNew_idempotent {α : Type} [DecidableEq α] (l : List α) (a : α) :
    insertNew (insertNew l a) a = insertNew l a := by
  have hmem : a ∈ insertNew l a := (mem_insertNew).mpr (Or.inr rfl)
  exact insertNew_of_mem hmem

/-! ## From DiffInterface

`ZeroRel` is an equivalence because the three laws are fields of the
observer. The historical file then forms a quotient. This slice stops
before that quotient. -/

structure DiffObs (X R : Type) where
  delta : X → X → R
  Zero : R → Prop
  zero_refl : ∀ x, Zero (delta x x)
  zero_symm : ∀ {x y}, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ {x y z},
    Zero (delta x y) → Zero (delta y z) → Zero (delta x z)

private def archivedObserver {X R : Type} (O : DiffObs X R) : DiffInterface.DiffObs X R :=
  ⟨O.delta, O.Zero, O.zero_refl, O.zero_symm, O.zero_trans⟩

def ZeroRel {X R : Type} (O : DiffObs X R) (x y : X) : Prop :=
  DiffInterface.ZeroRel (archivedObserver O) x y

theorem zeroRel_equivalence {X R : Type} (O : DiffObs X R) :
    Equivalence (ZeroRel O) :=
  DiffInterface.zeroRel_equivalence (archivedObserver O)

def kernelObs {X V : Type} (view : X → V) : DiffObs X (V × V) :=
  let O := DiffInterface.kernelObs view
  ⟨O.delta, O.Zero, O.zero_refl, O.zero_symm, O.zero_trans⟩

theorem kernel_zeroRel {X V : Type} (view : X → V) (x y : X) :
    ZeroRel (kernelObs view) x y ↔ view x = view y :=
  DiffInterface.kernel_zeroRel view x y

/-! ## Boundary

If separation is inequality of a view into a carrier with decidable
equality, the fresh point is resolved. That case split is about the
codomain. The three-point edge above has no such view, and it leaves
the third point unresolved. -/

theorem ne_cotrans {V : Type} [DecidableEq V] {p q b : V} (h : p ≠ q) :
    p ≠ b ∨ b ≠ q := by
  by_cases hp : p = b
  · by_cases hq : b = q
    · exact absurd (hp.trans hq) h
    · exact Or.inr hq
  · exact Or.inl hp

theorem kernel_separation_cotrans {X V : Type} [DecidableEq V] (view : X → V)
    {p q b : X} (h : ¬ ZeroRel (kernelObs view) p q) :
    ¬ ZeroRel (kernelObs view) p b ∨ ¬ ZeroRel (kernelObs view) b q := by
  have hne : view p ≠ view q := by
    intro he
    exact h ((kernel_zeroRel view p q).mpr he)
  cases ne_cotrans hne with
  | inl hl =>
      exact Or.inl fun hz => hl ((kernel_zeroRel view p b).mp hz)
  | inr hr =>
      exact Or.inr fun hz => hr ((kernel_zeroRel view b q).mp hz)

end Eschaton

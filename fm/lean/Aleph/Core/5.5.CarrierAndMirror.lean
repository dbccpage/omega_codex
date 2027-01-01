import Init
import Aleph.«0.0.1.1.0.BooleanDifference»

set_option autoImplicit false

namespace Aleph.Models.Boundaries

namespace CarrierBoundary

/-!
# ANA-001 carrier and symmetry boundary

These are conditional facts about supplied relation carriers and a fixed Boolean
model. They do not construct an S(n) stage sequence or derive a carrier from `<>`.
The directed edge and the symmetric link retain different symmetry. Invariance
of a classifier is stated explicitly and is distinct from general equivariance.

Adapted from the supplied SnTower.lean. The duplicate SnTower_legacy.lean adds
no mathematics and is omitted. Proof bodies are retained.
-/


/-- A supplied irreflexive relation witness separates its endpoints. -/
theorem irrefl_witness_ne {α : Type} (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    {a b : α} (hab : r a b) : a ≠ b :=
  Aleph.CarrierCut.irrefl_witness_ne r hirr hab

/-- A supplied subsingleton carrier admits no irreflexive relation witness. -/
theorem no_witness_on_subsingleton {α : Type} (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    (hsub : ∀ x y : α, x = y) (a b : α) : ¬ r a b :=
  Aleph.CarrierCut.no_witness_on_subsingleton r hirr hsub a b

/-- The directed cut `D₂` on `Bool`: the single oriented, irreflexive arc `false → true`. -/
def D2 (x y : Bool) : Prop := x = false ∧ y = true

/-- Every endomap of `Bool` preserving and reflecting
`D₂` is the identity: the directed irreflexive cut breaks all permutation symmetry. -/
theorem oriented_rigid (g : Bool → Bool)
    (h : ∀ x y, D2 x y ↔ D2 (g x) (g y)) : ∀ x, g x = x := by
  have hft : D2 (g false) (g true) := (h false true).mp ⟨rfl, rfl⟩
  intro x
  cases x with
  | false => exact hft.1
  | true => exact hft.2

/-- The symmetric link `S₂` on `Bool`: the transposition-invariant distinction `x ≠ y`. -/
def S2 (x y : Bool) : Prop := x ≠ y

/-- Boolean negation is an automorphism of the symmetric link `S₂`. -/
theorem swap_is_S2_automorphism : ∀ x y, S2 x y ↔ S2 (!x) (!y) := by
  intro x y
  cases x <;> cases y <;> simp [S2]

/-- A swap-invariant classifier has equal values on the two endpoints.
This does not exclude nonconstant equivariant maps into a target that also swaps. -/
theorem swapInvariant_classifier_cannot_separate (f : Bool → Bool)
    (hinv : ∀ x, f (!x) = f x) : f false = f true :=
  Aleph.CarrierCut.swap_invariant_classifier_agrees f hinv

end CarrierBoundary

namespace MirrorWitnessTransport

/-!
Finite witness transport for the six mirror/descent prompts supplied on 2026-12-04.
The implications use only their displayed receipts. No analytic GRH claim is made.
-/

theorem presentation_ne_of_receipts {X R : Type} (D : X → X → R) (Z : R → Prop)
    (a b : X) (zero : Z (D a a)) (different : ¬ Z (D a b)) : a ≠ b := by
  intro equal
  cases equal
  exact different zero

theorem no_counterexample_of_transport {A B : Type} (badA : A → Prop) (badB : B → Prop)
    (move : ∀ a, badA a → ∃ b, badB b) (exclude : ∀ b, ¬ badB b) :
    ∀ a, ¬ badA a := by
  intro a bad
  obtain ⟨b, witness⟩ := move a bad
  exact exclude b witness

theorem forward_receipt {P Q : Prop} (rule : P → Q) (receipt : P) : Q := rule receipt

theorem reverse_negative_receipt {P Q : Prop} (rule : Q → P) (receipt : ¬ P) : ¬ Q :=
  fun q => receipt (rule q)

theorem forward_negative_open_true : (False → True) ∧ ¬ False ∧ True :=
  ⟨False.elim, id, True.intro⟩

theorem forward_negative_open_false : (False → False) ∧ ¬ False ∧ ¬ False :=
  ⟨id, id, id⟩

theorem reverse_positive_open_true : (True → True) ∧ True ∧ True :=
  ⟨id, True.intro, True.intro⟩

theorem reverse_positive_open_false : (False → True) ∧ True ∧ ¬ False :=
  ⟨False.elim, True.intro, id⟩

/-- false represents +1 and true represents -1. -/
theorem uniform_sign_law_transports {X : Type} (f : X → Bool) (T : X → X)
    (c : Bool) (law : ∀ x, f (T x) = Bool.xor c (f x)) (a b : X)
    (receipt : f (T a) = f a) : f (T b) = f b := by
  have atA := law a
  have atB := law b
  cases c <;> cases h : f a <;> simp_all

theorem uniform_sign_agreement_iff {X : Type} (f : X → Bool) (T : X → X)
    (c : Bool) (law : ∀ x, f (T x) = Bool.xor c (f x)) (a b : X) :
    f (T a) = f a ↔ f (T b) = f b :=
  ⟨uniform_sign_law_transports f T c law a b,
   uniform_sign_law_transports f T c law b a⟩

abbrev Units12 := Bool × Bool

def residue : Units12 → Nat
  | (false, false) => 1
  | (true, false) => 5
  | (false, true) => 7
  | (true, true) => 11

def mul (x y : Units12) : Units12 := (Bool.xor x.1 y.1, Bool.xor x.2 y.2)
def twist (x : Units12) : Units12 := mul (true, false) x
def report (x : Units12) : Nat := residue x % 4

theorem multiplication_matches_residues : ∀ x y : Units12,
    residue (mul x y) = residue x * residue y % 12 := by
  intro ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem equal_report_cases : ∀ x y : Units12,
    report x = report y → y = x ∨ y = twist x := by
  intro ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def Descends (f : Units12 → Bool) : Prop := ∀ x y, report x = report y → f x = f y

theorem single_comparison_suffices (f : Units12 → Bool) (c : Bool)
    (law : ∀ x, f (twist x) = Bool.xor c (f x))
    (receipt : f (false, false) = f (true, false)) : Descends f := by
  intro x y sameReport
  have localReceipt : f (twist (false, false)) = f (false, false) := receipt.symm
  have agreement := uniform_sign_law_transports f twist c law (false, false) x localReceipt
  rcases equal_report_cases x y sameReport with equal | equal
  · cases equal; rfl
  · cases equal; exact agreement.symm

theorem character_single_comparison_iff_descent (f : Units12 → Bool)
    (hom : ∀ x y, f (mul x y) = Bool.xor (f x) (f y)) :
    Descends f ↔ f (false, false) = f (true, false) := by
  constructor
  · intro descent
    exact descent (false, false) (true, false) (by decide)
  · intro receipt
    exact single_comparison_suffices f (f (true, false))
      (fun x => hom (true, false) x) receipt

theorem first_character_descends : Descends (fun x => x.2) := by
  intro ⟨a, b⟩ ⟨c, d⟩ sameReport
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [report, residue]

theorem second_character_fails : ¬ Descends (fun x => x.1) := by
  intro reader
  have impossible := reader (false, false) (true, false) (by decide)
  exact Bool.noConfusion impossible

theorem same_operation_can_fail_uniformity :
    let f := fun x : Units12 => x.1 && x.2
    f (false, false) = f (true, false) ∧
    f (false, true) ≠ f (true, true) ∧
    ¬ ∃ c, ∀ x, f (twist x) = Bool.xor c (f x) := by
  refine ⟨rfl, by decide, ?_⟩
  intro ⟨c, law⟩
  have impossible := uniform_sign_law_transports (fun x : Units12 => x.1 && x.2)
    twist c law (false, false) (false, true) rfl
  exact Bool.noConfusion impossible

/-- The Gram determinant of the basis ((1,0),(N,1)) is AlephCore. -/
theorem shear_gram_determinant (N : Int) : 1 * (N * N + 1) - N * N = 1 := by
  omega

end MirrorWitnessTransport

end Aleph.Models.Boundaries

#print axioms Aleph.Models.Boundaries.CarrierBoundary.irrefl_witness_ne
#print axioms Aleph.Models.Boundaries.CarrierBoundary.no_witness_on_subsingleton
#print axioms Aleph.Models.Boundaries.CarrierBoundary.oriented_rigid
#print axioms Aleph.Models.Boundaries.CarrierBoundary.swap_is_S2_automorphism
#print axioms Aleph.Models.Boundaries.CarrierBoundary.swapInvariant_classifier_cannot_separate
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.presentation_ne_of_receipts
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.no_counterexample_of_transport
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.forward_receipt
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.reverse_negative_receipt
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.forward_negative_open_true
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.forward_negative_open_false
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.reverse_positive_open_true
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.reverse_positive_open_false
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.uniform_sign_law_transports
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.uniform_sign_agreement_iff
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.multiplication_matches_residues
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.equal_report_cases
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.single_comparison_suffices
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.character_single_comparison_iff_descent
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.first_character_descends
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.second_character_fails
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.same_operation_can_fail_uniformity
#print axioms Aleph.Models.Boundaries.MirrorWitnessTransport.shear_gram_determinant

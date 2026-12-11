import Aleph.«0.1.5.1.0.GeneratedTallyLaws»
import Aleph.«0.2.3.0.0.ObserverBridge»

/-!
# Additive interpretation of generated tallies

The admitted closure consists of `empty` and arbitrarily many applications of `extend`.
The tally datatype supplies these finite terms and its induction principle. Assigning a
value to one extension determines an additive map into every associative operation with
an identity. The two-element parity interpretation identifies zero and two extensions.
-/

namespace Aleph.FreeAdditiveTally

open Aleph.GeneratedCounting

universe u v

/-- Interpret each extension by adjoining the designated generator on the right. -/
def evaluate {M : Type u} (op : M → M → M) (zero generator : M) : Tally → M
  | .empty => zero
  | .extend n => op (evaluate op zero generator n) generator

/-- The image is the least family containing zero and closed under one admitted extension. -/
theorem generated_values_iff {M : Type u} (op : M → M → M) (zero generator value : M) :
    (∃ n, evaluate op zero generator n = value) ↔
      ∀ P : M → Prop, P zero → (∀ x, P x → P (op x generator)) → P value := by
  constructor
  · intro ⟨n, hn⟩ P atZero atNext
    exact hn ▸ tally_ind (fun t => P (evaluate op zero generator t)) atZero
      (fun t h => atNext (evaluate op zero generator t) h) n
  · intro inEveryClosedFamily
    apply inEveryClosedFamily (fun x => ∃ n, evaluate op zero generator n = x) ⟨.empty, rfl⟩
    intro x ⟨n, hn⟩
    exact ⟨.extend n, congrArg (fun m => op m generator) hn⟩

/-- The historical pointed recursor gives the same interpretation at its original universe. -/
theorem evaluate_eq_tallyRec {M : Type} (op : M → M → M) (zero generator : M) (n : Tally) :
    evaluate op zero generator n = tallyRec zero (fun a => op a generator) n := by
  induction n with
  | empty => rfl
  | extend n ih => exact congrArg (fun a => op a generator) ih

/-- Corresponding constructors of the two tally presentations support the same recursion. -/
theorem toArithmetic_rec {M : Sort u} (zero : M) (step : M → M) (n : Tally) :
    Aleph.Arithmetic.Tally.rec (motive := fun _ => M) zero (fun _ a => step a) (toArithmetic n) =
      Tally.rec (motive := fun _ => M) zero (fun _ a => step a) n := by
  induction n with
  | empty => rfl
  | extend n ih => exact congrArg step ih

/-- The inverse tally presentation transports the induction principle back to every arithmetic tally. -/
theorem arithmetic_induction (P : Aleph.Arithmetic.Tally → Prop) (atZero : P .zero)
    (atNext : ∀ n, P n → P (.next n)) (a : Aleph.Arithmetic.Tally) : P a := by
  have onGenerated := tally_ind (fun n => P (toArithmetic n)) atZero
    (fun n h => atNext (toArithmetic n) h) (fromArithmetic a)
  exact (to_fromArithmetic a) ▸ onGenerated

/-- An interpretation sends zero and one to their designated values and preserves addition. -/
def Additive {M : Type u} (op : M → M → M) (zero generator : M) (f : Tally → M) : Prop :=
  f .empty = zero ∧ f tOne = generator ∧ ∀ a b, f (tAdd a b) = op (f a) (f b)

theorem evaluate_additive {M : Type u} (op : M → M → M) (zero generator : M)
    [Std.Associative op] [Std.LawfulIdentity op zero] :
    Additive op zero generator (evaluate op zero generator) := by
  refine ⟨rfl, Std.LawfulLeftIdentity.left_id generator, ?_⟩
  intro a b
  induction b with
  | empty => exact (Std.LawfulRightIdentity.right_id (evaluate op zero generator a)).symm
  | extend b ih =>
    exact (congrArg (fun m => op m generator) ih).trans
      (Std.Associative.assoc (evaluate op zero generator a) (evaluate op zero generator b) generator)

/-- Uniqueness uses just the values at zero and one and the supplied addition law. -/
theorem additive_unique {M : Type u} {op : M → M → M} {zero generator : M} {f : Tally → M}
    (laws : Additive op zero generator f) (n : Tally) : f n = evaluate op zero generator n := by
  induction n with
  | empty => exact laws.1
  | extend n ih =>
    calc
      f (.extend n) = f (tAdd n tOne) := congrArg f (tAdd_one_right n).symm
      _ = op (f n) (f tOne) := laws.2.2 n tOne
      _ = op (evaluate op zero generator n) generator := by rw [ih, laws.2.1]
      _ = evaluate op zero generator (.extend n) := rfl

/-- A designated element in a monoid extends to exactly one additive interpretation, pointwise. -/
theorem free_additive {M : Type u} (op : M → M → M) (zero generator : M)
    [Std.Associative op] [Std.LawfulIdentity op zero] :
    ∃ f : Tally → M, Additive op zero generator f ∧
      ∀ g : Tally → M, Additive op zero generator g → ∀ n, g n = f n :=
  ⟨evaluate op zero generator, evaluate_additive op zero generator, fun _ laws => additive_unique laws⟩

/-- The host natural-number readout realizes the unique interpretation sending one extension to one. -/
theorem nat_interpretation (n : Tally) : tallyToNat n = evaluate Nat.add 0 1 n :=
  additive_unique (op := Nat.add) (zero := 0) (generator := 1)
    (f := tallyToNat) ⟨rfl, rfl, tallyToNat_add⟩ n

/-- A finite successor-closed reading of the same syntax, using addition modulo two. -/
def parity : Tally → Bool := evaluate Bool.xor false true

theorem parity_additive : Additive Bool.xor false true parity := by
  letI : Std.Associative Bool.xor := ⟨fun a b c => by cases a <;> cases b <;> cases c <;> rfl⟩
  letI : Std.LawfulIdentity Bool.xor false :=
    { left_id := fun a => by cases a <;> rfl
      right_id := fun a => by cases a <;> rfl }
  exact evaluate_additive Bool.xor false true

/-- The finite model distinguishes the first extension, then repeats its initial reading. -/
theorem parity_orbit : parity .empty = false ∧ parity tOne = true ∧ parity tTwo = false :=
  ⟨rfl, rfl, rfl⟩

theorem parity_obstruction : Aleph.Obstruction.O parity tallyToNat .empty tTwo :=
  ⟨rfl, by decide⟩

theorem parity_cannot_decode_count : ¬ Aleph.Obstruction.Factors parity tallyToNat :=
  Aleph.Obstruction.O_blocks_factors parity tallyToNat parity_obstruction

/-- Any refinement decoding the count must distinguish the two terms identified by parity. -/
theorem count_refinement_separates {R : Type v} (extra : Tally → R)
    (decoded : Aleph.Obstruction.Factors (Aleph.Refinement.Joint parity extra) tallyToNat) :
    extra .empty ≠ extra tTwo :=
  Aleph.ReportDescent.added_coordinate_must_separate parity_obstruction extra decoded

theorem count_coordinate_decodes :
    Aleph.Obstruction.Factors (Aleph.Refinement.Joint parity tallyToNat) tallyToNat :=
  ⟨Prod.snd, fun _ => rfl⟩

#print axioms generated_values_iff
#print axioms free_additive
#print axioms toArithmetic_rec
#print axioms arithmetic_induction
#print axioms parity_cannot_decode_count
#print axioms count_refinement_separates

end Aleph.FreeAdditiveTally

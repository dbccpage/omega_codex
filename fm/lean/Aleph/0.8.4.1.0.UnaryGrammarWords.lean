import Aleph.«0.8.4.1.1.GrammarDepthCeiling»
import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
# Word representation for a fixed unary grammar

A finite unary term has one atom and an ordered list of surrounding operators,
outermost first. Evaluation applies these operators to the atom from the inside
out. The term type and its declaration predicates are the existing PaperER007
ones; each alphabet, primitive meaning and admissibility predicate is supplied.
-/

namespace Aleph.UnaryGrammar

open PaperER007 PaperER007.FixedAlphabetTerm

universe u v w
variable {Symbol : Type u} {Operator : Type v} {Value : Type w}

/-- A word holds the enclosing operators in their written order and the atom. -/
abbrev Word (Symbol : Type u) (Operator : Type v) := List Operator × Symbol

/-- Encode the full syntax, including repeated operators. -/
def encode : FixedAlphabetTerm Symbol Operator → Word Symbol Operator
  | .atom a => ([], a)
  | .unary op body => let (ops, a) := encode body; (op :: ops, a)

def decode (word : Word Symbol Operator) : FixedAlphabetTerm Symbol Operator :=
  word.1.foldr FixedAlphabetTerm.unary (.atom word.2)

theorem decode_encode (term : FixedAlphabetTerm Symbol Operator) : decode (encode term) = term := by
  induction term with
  | atom a => rfl
  | unary op body ih => simpa [encode, decode] using congrArg (FixedAlphabetTerm.unary op) ih

theorem encode_decode (word : Word Symbol Operator) : encode (decode word) = word := by
  obtain ⟨ops,a⟩ := word
  induction ops with
  | nil => rfl
  | cons op ops ih => simpa [encode, decode] using congrArg (fun (w : Word Symbol Operator) => (op :: w.1, w.2)) ih

/-- The arbitrary hosted interpretation of the source syntax. -/
def eval (atom : Symbol → Value) (applyOp : Operator → Value → Value) :
    FixedAlphabetTerm Symbol Operator → Value
  | .atom a => atom a
  | .unary op body => applyOp op (eval atom applyOp body)

/-- Evaluation of any serialized word agrees with its reconstructed term. -/
theorem eval_decode (atom : Symbol → Value) (applyOp : Operator → Value → Value)
    (word : Word Symbol Operator) :
    eval atom applyOp (decode word) = word.1.foldr applyOp (atom word.2) := by
  obtain ⟨ops,a⟩ := word
  induction ops with
  | nil => rfl
  | cons op ops ih => simpa [decode, eval] using congrArg (applyOp op) ih

/-- The Boolean test checks precisely the source's two declaration predicates. -/
def check (symbol : Symbol → Bool) (operator : Operator → Bool) (word : Word Symbol Operator) : Bool :=
  symbol word.2 && word.1.all operator

theorem check_exact (symbol : Symbol → Bool) (operator : Operator → Bool) (word : Word Symbol Operator) :
    check symbol operator word = true ↔
      declarationsPreserved (fun a => symbol a = true) (fun op => operator op = true) (decode word) := by
  obtain ⟨ops,a⟩ := word
  induction ops with
  | nil => simp [check, decode, declarationsPreserved, symbolsDeclared, operatorsDeclared]
  | cons op ops ih =>
    simp only [check, decode, List.foldr_cons, List.all_cons, Bool.and_eq_true_iff, declarationsPreserved,
      symbolsDeclared, operatorsDeclared] at ih ⊢
    constructor
    · rintro ⟨ha,ho,hs⟩
      obtain ⟨atomOK,restOK⟩ := ih.mp ⟨ha,hs⟩
      exact ⟨atomOK,ho,restOK⟩
    · rintro ⟨ha,ho,hs⟩
      obtain ⟨atomOK,restOK⟩ := ih.mpr ⟨ha,hs⟩
      exact ⟨atomOK,ho,restOK⟩

/-- Nesting repeats precisely the admitted operator at the front of the word. -/
theorem encode_nest (op : Operator) (depth : Nat) (term : FixedAlphabetTerm Symbol Operator) :
    encode (nest op depth term) = (List.replicate depth op ++ (encode term).1, (encode term).2) := by
  induction depth with
  | zero => rfl
  | succ depth ih => simp [nest, encode, ih, List.replicate_succ]

/-- Keeping only the atom loses an operator that changes its interpretation. -/
theorem atom_only_collision :
    let a : FixedAlphabetTerm Bool Unit := .atom false
    let b : FixedAlphabetTerm Bool Unit := .unary () a
    Aleph.Obstruction.O (fun t => (encode t).2) (eval id (fun _ => Bool.not)) a b :=
  ⟨rfl, by decide⟩

theorem atom_only_no_decoder :
    ¬ Aleph.Obstruction.Factors (fun t : FixedAlphabetTerm Bool Unit => (encode t).2)
      (eval id (fun _ => Bool.not)) :=
  Aleph.Obstruction.O_blocks_factors _ _ atom_only_collision

#print axioms decode_encode
#print axioms encode_decode
#print axioms eval_decode
#print axioms check_exact
#print axioms encode_nest
#print axioms atom_only_collision
#print axioms atom_only_no_decoder

end Aleph.UnaryGrammar

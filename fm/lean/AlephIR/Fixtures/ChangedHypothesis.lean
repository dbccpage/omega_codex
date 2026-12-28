-- Adversarial: changed hypothesis. An extra guard makes it a different law:
-- the classifier conclusion is identical, the telescope is not. A detector
-- that peels hypotheses and joins on conclusion shape alone must not call
-- these the same law; the guard stays on the edge.
namespace Adv.ChangedHypothesis

def op (n : Nat) : Nat := n

theorem classifies (x y : Nat) : op x = op y ↔ x = y := Iff.rfl

theorem classifies_guarded (x y : Nat) (_h : 0 < x) : op x = op y ↔ x = y :=
  Iff.rfl

def LawPlain (n : Nat) : Prop := n = n

def LawGuarded (n : Nat) (_h : 0 < n) : Prop := n = n

theorem plain_zero : LawPlain 0 := rfl

theorem guarded_zero_vacuous : ¬ ∃ h : 0 < 0, LawGuarded 0 h :=
  fun ⟨h, _⟩ => Nat.lt_irrefl 0 h

end Adv.ChangedHypothesis

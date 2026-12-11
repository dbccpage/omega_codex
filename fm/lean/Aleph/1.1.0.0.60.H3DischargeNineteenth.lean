/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeNineteenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
Nineteenth discharge. One chosen pair rewrite on three terms.

Task: reach one term from a three-term state that carries the pair `0 r 2`.
Comparison class: the one-pair rewrite that writes `1` for `0` in that pair.
Cost measure: the term count `n`.
The image keeps `n = 3` and the pair `1 r 2`.

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Carrier shape follows `side_partial_eq` on a standalone state.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeNineteenth

structure PSt where
  n : Nat
  pair : Option (Nat × Nat)
  deriving DecidableEq, Repr

inductive Kind where
  | addTerm
  | addAssertion (x y : Nat)
  | remove
  | rewriteOne (old survivor : Nat)
  deriving DecidableEq, Repr

def rewrite (old survivor t : Nat) : Nat :=
  if t = old then survivor else t

def apply (s : PSt) : Kind → PSt
  | .addTerm => { s with n := s.n + 1 }
  | .addAssertion x y => { s with pair := some (x, y) }
  | .remove => { s with pair := none }
  | .rewriteOne old survivor =>
    match s.pair with
    | none => s
    | some p => { s with pair := some (rewrite old survivor p.1, rewrite old survivor p.2) }

def start3 : PSt := ⟨3, some (0, 2)⟩

theorem side_partial_eq :
    apply start3 (.rewriteOne 0 1) = ⟨3, some (1, 2)⟩ := by
  rfl

theorem rewrite_keeps_three :
    (apply start3 (.rewriteOne 0 1)).n = 3 :=
  rfl

end WitnessedDifference.H3DischargeNineteenth

import Aleph.«0.1.5.1.1.FreeAdditiveTally»
import Aleph.«0.1.5.2.0.BalanceCompletion»

/-!
# A designated group element determines an additive balance map

AuthorityEffect: None.

The generated tally maps into the supplied group by iterating its designated element.
The existing balance quotient extends that tally map to formal differences. The two
uniqueness statements compose, so zero, one and addition determine the whole map.
-/

set_option autoImplicit false

namespace Aleph.FreeAdditiveBalance

open Aleph.GeneratedCounting Aleph.Arithmetic.Balance Aleph.FreeAdditiveTally

/-- The map on formal differences is determined by the image of one, also for a noncommutative target group. -/
theorem free_additive_balance {G : Type} (g : GroupStruct G) (generator : G) :
    ∃ f : BalInt → G,
      (f bZero = g.zero ∧ f bOne = generator ∧
        ∀ x y, f (bAdd x y) = g.add (f x) (f y)) ∧
      ∀ h : BalInt → G, h bZero = g.zero → h bOne = generator →
        (∀ x y, h (bAdd x y) = g.add (h x) (h y)) → ∀ x, h x = f x := by
  letI : Std.Associative g.add := ⟨g.assoc⟩
  letI : Std.LawfulIdentity g.add g.zero := { left_id := g.zero_add, right_id := g.add_zero }
  have laws := evaluate_additive g.add g.zero generator
  obtain ⟨f, adds, extendsTally, unique⟩ := balInt_universal_property g
    (evaluate g.add g.zero generator) laws.1 laws.2.2
  refine ⟨f, ⟨(extendsTally .empty).trans laws.1,
    (extendsTally tOne).trans laws.2.1, adds⟩, ?_⟩
  intro h hZero hOne hAdd
  apply unique h hAdd
  have restricts : Additive g.add g.zero generator (fun n => h (embedTally n)) :=
    ⟨hZero, hOne, fun a b => (congrArg h (embedTally_add a b)).trans (hAdd _ _)⟩
  exact additive_unique restricts

/-- The original integer readout realizes the additive interpretation at generator one. -/
theorem integer_readout :
    balIntToInt bZero = 0 ∧ balIntToInt bOne = 1 ∧
      ∀ x y, balIntToInt (bAdd x y) = balIntToInt x + balIntToInt y :=
  ⟨rfl, rfl, balIntToInt_add⟩

/-- Every additive map to host integers which sends one to one agrees with the quotient readout. -/
theorem integer_readout_unique (h : BalInt → Int) (hZero : h bZero = 0) (hOne : h bOne = 1)
    (hAdd : ∀ x y, h (bAdd x y) = h x + h y) (z : BalInt) : h z = balIntToInt z := by
  let integers : GroupStruct Int :=
    { zero := 0, add := (· + ·), neg := (- ·), zero_add := Int.zero_add,
      add_zero := Int.add_zero, assoc := Int.add_assoc,
      add_neg := Int.add_right_neg, neg_add := Int.add_left_neg }
  obtain ⟨_, _, unique⟩ := free_additive_balance integers 1
  exact (unique h hZero hOne hAdd z).trans
    (unique balIntToInt integer_readout.1 integer_readout.2.1 integer_readout.2.2 z).symm

#print axioms free_additive_balance
#print axioms integer_readout
#print axioms integer_readout_unique

end Aleph.FreeAdditiveBalance

import Aleph.«1.2.0.0.47.TorsorAndOperations»
import WitnessedDifference.FourReturnRepair

namespace WitnessedDifference.BinaryReturnLift
open OmegaCodex.TorsorAndOperations (C2 c2Mul c2Mul_id_right)
open FourReturnRepair (ReturnRow turn reverseOrder)

abbrev Lift := C2 × C2

def shift (k : C2) (x : Lift) : Lift := (x.1, c2Mul k x.2)

/-- The first entry is the visible history and the second entry is the
    supplied two-element kernel, which acts on either side by translation. -/
structure CentralLiftLaw (op : Lift → Lift → Lift) : Prop where
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  projection : ∀ x y, (op x y).1 = c2Mul x.1 y.1
  kernelLeft : ∀ k x, op (.e,k) x = shift k x
  kernelRight : ∀ k x, op x (.e,k) = shift k x

def identity : Lift := (.e,.e)
def step : Lift := (.r,.e)
def kernel : Lift := (.e,.r)

def product (carry : C2) (x y : Lift) : Lift :=
  (c2Mul x.1 y.1, c2Mul (c2Mul x.2 y.2)
    (if x.1 = .r ∧ y.1 = .r then carry else .e))

theorem two_products_satisfy_lift_laws (carry : C2) : CentralLiftLaw (product carry) := by
  constructor
  · rintro ⟨a,k⟩ ⟨b,l⟩ ⟨c,m⟩
    cases carry <;> cases a <;> cases b <;> cases c <;> cases k <;> cases l <;> cases m <;> rfl
  · intro x y
    rfl
  · rintro k ⟨a,l⟩
    cases k <;> cases a <;> cases l <;> rfl
  · rintro k ⟨a,l⟩
    cases k <;> cases a <;> cases l <;> rfl

theorem lift_product_is_determined_by_the_square (op : Lift → Lift → Lift)
    (law : CentralLiftLaw op) : op = product (op step step).2 := by
  have strip (a b k l : C2) :
      op (a,k) (b,l) = shift (c2Mul k l) (op (a,.e) (b,.e)) := by
    have left : op (.e,k) (a,.e) = (a,k) := by
      rw [law.kernelLeft]
      simp [shift, c2Mul_id_right]
    have right : op (b,.e) (.e,l) = (b,l) := by
      rw [law.kernelRight]
      simp [shift, c2Mul_id_right]
    calc
      _ = op (op (.e,k) (a,.e)) (op (b,.e) (.e,l)) := by rw [left, right]
      _ = op (op (.e,k) (op (a,.e) (b,.e))) (.e,l) := by
        rw [law.assoc (.e,k) (a,.e) (op (b,.e) (.e,l)), ← law.assoc (a,.e) (b,.e) (.e,l),
          ← law.assoc (.e,k) (op (a,.e) (b,.e)) (.e,l)]
      _ = shift (c2Mul k l) (op (a,.e) (b,.e)) := by
        rw [law.kernelRight, law.kernelLeft]
        rcases op (a,.e) (b,.e) with ⟨p,q⟩
        cases k <;> cases l <;> cases q <;> rfl
  have even : (op step step).1 = .e := law.projection step step
  funext x y
  rcases x with ⟨a,k⟩
  rcases y with ⟨b,l⟩
  rw [strip]
  cases a <;> cases b
  · rw [law.kernelLeft]; simp [shift, product, c2Mul]
  · rw [law.kernelLeft]; simp [shift, product, c2Mul]
  · rw [law.kernelRight]; simp [shift, product, c2Mul]
  · change shift (c2Mul k l) (op step step) = product (op step step).2 (.r,k) (.r,l)
    exact Prod.ext even rfl

theorem split_lift_has_no_order_four_element (x : Lift) : product .e x x = identity := by
  rcases x with ⟨a,k⟩
  cases a <;> cases k <;> rfl

theorem nonsplit_lift_has_distinct_half_turn :
    product .r step step = kernel ∧ kernel ≠ identity ∧ product .r kernel kernel = identity := by
  decide +kernel

theorem half_turn_is_independent_of_visible_lift (x : Lift) (visible : x.1 = .r) :
    product .r x x = kernel := by
  rcases x with ⟨a,k⟩
  change a = .r at visible
  subst a
  cases k <;> rfl

def reverseLift (x : Lift) : Lift :=
  (x.1, c2Mul x.2 x.1)

theorem reversing_lifts_preserves_product_and_projection (x y : Lift) :
    reverseLift (product .r x y) = product .r (reverseLift x) (reverseLift y) ∧
      (reverseLift x).1 = x.1 := by
  rcases x with ⟨a,k⟩
  rcases y with ⟨b,l⟩
  cases a <;> cases b <;> cases k <;> cases l <;> exact ⟨rfl,rfl⟩

theorem no_visible_step_lift_fixed_by_reversal (x : Lift) (visible : x.1 = .r) :
    reverseLift x ≠ x := by
  rcases x with ⟨a,k⟩
  change a = .r at visible
  subst a
  cases k <;> decide +kernel

def act {A : Type} : Lift → ReturnRow A → ReturnRow A
  | (.e,.e), row => row
  | (.r,.e), row => turn row
  | (.e,.r), row => turn (turn row)
  | (.r,.r), row => turn (turn (turn row))

theorem nonsplit_lift_acts_on_four_positions {A : Type} (x y : Lift) (row : ReturnRow A) :
    act (product .r x y) row = act x (act y row) := by
  rcases x with ⟨a,k⟩
  rcases y with ⟨b,l⟩
  cases row
  cases a <;> cases b <;> cases k <;> cases l <;> rfl

theorem operation_reversal_effect_is_return_order_reversal {A : Type} (x : Lift) (row : ReturnRow A) :
    act (reverseLift x) row = reverseOrder (act x (reverseOrder row)) := by
  rcases x with ⟨a,k⟩
  cases row
  cases a <;> cases k <;> rfl

theorem c2_action_cannot_retain_a_half_turn {A : Type} (effect : C2 → A → A)
    (unit : ∀ x, effect .e x = x)
    (compose : ∀ (x y : C2) a, effect (c2Mul x y) a = effect x (effect y a)) (a : A) :
    effect .r (effect .r a) = a :=
  (compose .r .r a).symm.trans (unit a)

theorem one_place_hides_even_the_nonsplit_half_turn (effect : Lift → Unit → Unit) :
    effect kernel () = effect identity () :=
  Subsingleton.elim _ _

theorem nonsplit_half_turn_can_change_a_staging :
    let row : ReturnRow (OmegaCodex.Core.Staging (Fin 1)) :=
      ⟨fun _ => 1, fun _ => 0, fun _ => -1, fun _ => 0⟩
    (kernel : Lift).1 = identity.1 ∧
      FourReturnRepair.oddFirst (act kernel row) 0 ≠ FourReturnRepair.oddFirst row 0 := by
  decide +kernel

#print axioms two_products_satisfy_lift_laws
#print axioms lift_product_is_determined_by_the_square
#print axioms split_lift_has_no_order_four_element
#print axioms nonsplit_lift_has_distinct_half_turn
#print axioms half_turn_is_independent_of_visible_lift
#print axioms reversing_lifts_preserves_product_and_projection
#print axioms no_visible_step_lift_fixed_by_reversal
#print axioms nonsplit_lift_acts_on_four_positions
#print axioms operation_reversal_effect_is_return_order_reversal
#print axioms c2_action_cannot_retain_a_half_turn
#print axioms one_place_hides_even_the_nonsplit_half_turn
#print axioms nonsplit_half_turn_can_change_a_staging
end WitnessedDifference.BinaryReturnLift

import WitnessedDifference.BinaryReturnLift

namespace WitnessedDifference.ReturnOrbit
open BinaryReturnLift (Lift product step)

def advance {A : Type} (next : A → A) : Nat → A → A
  | 0, a => a
  | n+1, a => next (advance next n a)

theorem advance_add {A : Type} (next : A → A) (n m : Nat) (a : A) :
    advance next (n+m) a = advance next n (advance next m a) := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add]; exact congrArg next ih

def follow {A : Type} (next undo : A → A) : List Bool → A → A
  | [], a => a
  | direction :: tail, a => follow next undo tail (if direction then next a else undo a)

theorem inverse_pair_cancels_in_any_continuation {A : Type} (next undo : A → A)
    (left : ∀ a, undo (next a) = a) (right : ∀ a, next (undo a) = a)
    (tail : List Bool) (a : A) :
    follow next undo (true :: false :: tail) a = follow next undo tail a ∧
      follow next undo (false :: true :: tail) a = follow next undo tail a := by
  change follow next undo tail (undo (next a)) = _ ∧ follow next undo tail (next (undo a)) = _
  rw [left, right]
  exact ⟨rfl,rfl⟩

theorem own_undo_forces_half_turn_collapse {A : Type} (next undo : A → A)
    (left : ∀ a, undo (next a) = a) (same : undo = next) (a : A) :
    advance next 2 a = a := by
  subst undo
  exact left a

/-- The only even arrivals are the initial state and the state after two steps. -/
def TwoEvenArrivals {A : Type} (next : A → A) (a : A) : Prop :=
  ∀ k, advance next (2*k) a = a ∨ advance next (2*k) a = advance next 2 a

theorem two_even_arrivals_force_four_step_closure {A : Type} (next : A → A)
    (injective : Function.Injective next) (a : A)
    (retains : advance next 2 a ≠ a) (evenArrivals : TwoEvenArrivals next a) :
    advance next 4 a = a := by
  rcases evenArrivals 2 with closes | repeats
  · exact closes
  · exact (retains (injective (injective repeats))).elim

def labelIndex : Lift → Nat
  | (.e,.e) => 0
  | (.r,.e) => 1
  | (.e,.r) => 2
  | (.r,.r) => 3

def orbit {A : Type} (next : A → A) (a : A) (label : Lift) : A :=
  advance next (labelIndex label) a

theorem recovered_orbit_intertwines_step {A : Type} (next : A → A) (a : A)
    (closes : advance next 4 a = a) (x : Lift) :
    orbit next a (product .r step x) = next (orbit next a x) := by
  rcases x with ⟨p,q⟩
  cases p <;> cases q <;> first | rfl | exact closes.symm

theorem recovered_orbit_intertwines_product {A : Type} (next : A → A) (a : A)
    (closes : advance next 4 a = a) (x y : Lift) :
    orbit next a (product .r x y) = advance next (labelIndex x) (orbit next a y) := by
  have commutes (i : Lift) := recovered_orbit_intertwines_step next a closes i
  rcases x with ⟨p,q⟩
  cases p <;> cases q
  · rcases y with ⟨low,high⟩
    cases low <;> cases high <;> rfl
  · calc
      _ = orbit next a (product .r step (product .r step y)) := by
        rcases y with ⟨low,high⟩
        cases low <;> cases high <;> rfl
      _ = _ := by rw [commutes, commutes]; rfl
  · exact commutes y
  · calc
      _ = orbit next a (product .r step (product .r step (product .r step y))) := by
        rcases y with ⟨low,high⟩
        cases low <;> cases high <;> rfl
      _ = _ := by rw [commutes, commutes, commutes]; rfl

theorem orbit_has_exactly_four_distinct_labels {A : Type} (next : A → A)
    (injective : Function.Injective next) (a : A)
    (closes : advance next 4 a = a) (retains : advance next 2 a ≠ a) :
    Function.Injective (orbit next a) := by
  have one (h : a = next a) : False := retains ((congrArg next h).symm.trans h.symm)
  have two (h : a = next (next a)) : False := retains h.symm
  have zeroThree (h : a = next (next (next a))) : False :=
    one ((congrArg next h).trans closes).symm
  have oneTwo (h : next a = next (next a)) : False := one (injective h)
  have three (h : next a = next (next (next a))) : False := two (injective h)
  have twoThree (h : next (next a) = next (next (next a))) : False := oneTwo (injective h)
  intro x y same
  rcases x with ⟨px,qx⟩
  rcases y with ⟨py,qy⟩
  cases px <;> cases qx <;> cases py <;> cases qy <;>
    first
    | rfl
    | exact (one same).elim
    | exact (one same.symm).elim
    | exact (two same).elim
    | exact (two same.symm).elim
    | exact (zeroThree same).elim
    | exact (zeroThree same.symm).elim
    | exact (oneTwo same).elim
    | exact (oneTwo same.symm).elim
    | exact (three same).elim
    | exact (three same.symm).elim
    | exact (twoThree same).elim
    | exact (twoThree same.symm).elim

theorem closing_orbit_factors_all_forward_histories {A : Type} (next : A → A) (a : A)
    (closes : advance next 4 a = a) (n : Nat) :
    advance next n a = advance next (n % 4) a := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 4
    · rw [Nat.mod_eq_of_lt small]
    · have shape : n = (n-4)+4 := by omega
      have below : n-4 < n := by omega
      have reduced : advance next n a = advance next (n-4) a := by
        calc
          _ = advance next ((n-4)+4) a := congrArg (fun k => advance next k a) shape
          _ = _ := by rw [advance_add, closes]
      have residues : (n-4) % 4 = n % 4 := by omega
      rw [reduced, ih _ below, residues]

theorem two_even_arrival_criterion_is_exact {A : Type} (next : A → A)
    (injective : Function.Injective next) (a : A) (retains : advance next 2 a ≠ a) :
    TwoEvenArrivals next a ↔ advance next 4 a = a := by
  constructor
  · exact two_even_arrivals_force_four_step_closure next injective a retains
  · intro closes k
    rw [closing_orbit_factors_all_forward_histories next a closes (2*k)]
    have residue : (2*k)%4 = 0 ∨ (2*k)%4 = 2 := by omega
    rcases residue with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl

private def labelOfSmall : Nat → Lift
  | 0 => (.e,.e)
  | 1 => (.r,.e)
  | 2 => (.e,.r)
  | _ => (.r,.r)

private theorem label_round_trip (n : Nat) (small : n < 4) : labelIndex (labelOfSmall n) = n := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> rfl

theorem arrival_equality_is_exactly_mod_four {A : Type} (next : A → A)
    (injective : Function.Injective next) (a : A) (retains : advance next 2 a ≠ a)
    (evenArrivals : TwoEvenArrivals next a) (m n : Nat) :
    advance next m a = advance next n a ↔ m % 4 = n % 4 := by
  have closure := two_even_arrivals_force_four_step_closure next injective a retains evenArrivals
  rw [closing_orbit_factors_all_forward_histories next a closure m,
    closing_orbit_factors_all_forward_histories next a closure n]
  have identifies := orbit_has_exactly_four_distinct_labels next injective a closure retains
  have hm := label_round_trip (m%4) (Nat.mod_lt _ (by decide))
  have hn := label_round_trip (n%4) (Nat.mod_lt _ (by decide))
  constructor
  · intro same
    have labels : orbit next a (labelOfSmall (m%4)) = orbit next a (labelOfSmall (n%4)) := by
      unfold orbit
      rw [hm, hn]
      exact same
    have h := congrArg labelIndex (identifies labels)
    rw [hm, hn] at h
    exact h
  · intro same
    rw [same]

def historyLabel : List Bool → Lift → Lift
  | [], label => label
  | direction :: tail, label =>
    historyLabel tail (product .r (if direction then step else (.r,.r)) label)

theorem reversible_histories_follow_the_recovered_lift {A : Type} (next undo : A → A)
    (left : ∀ x, undo (next x) = x) (a : A)
    (closes : advance next 4 a = a) (word : List Bool) (label : Lift) :
    follow next undo word (orbit next a label) = orbit next a (historyLabel word label) := by
  have backward (label : Lift) :
      undo (orbit next a label) = orbit next a (product .r (.r,.r) label) := by
    have products : product .r step (product .r (.r,.r) label) = label := by
      rcases label with ⟨p,q⟩
      cases p <;> cases q <;> rfl
    have shift := recovered_orbit_intertwines_step next a closes (product .r (.r,.r) label)
    rw [products] at shift
    exact (congrArg undo shift).trans (left _)
  induction word generalizing label with
  | nil => rfl
  | cons direction tail ih =>
    cases direction
    · simp only [follow, historyLabel, Bool.false_eq_true, if_false, backward]
      exact ih _
    · simp only [follow, historyLabel, if_true, ← recovered_orbit_intertwines_step next a closes]
      exact ih _

theorem reversible_arrivals_equal_iff_lifted_labels_equal {A : Type} (next undo : A → A)
    (left : ∀ x, undo (next x) = x) (a : A)
    (retains : advance next 2 a ≠ a) (evenArrivals : TwoEvenArrivals next a)
    (u v : List Bool) :
    follow next undo u a = follow next undo v a ↔
      historyLabel u BinaryReturnLift.identity = historyLabel v BinaryReturnLift.identity := by
  have injective : Function.Injective next := fun _ _ h => by
    have same := congrArg undo h
    rwa [left, left] at same
  have closes := two_even_arrivals_force_four_step_closure next injective a retains evenArrivals
  change follow next undo u (orbit next a BinaryReturnLift.identity) =
    follow next undo v (orbit next a BinaryReturnLift.identity) ↔ _
  rw [reversible_histories_follow_the_recovered_lift next undo left a closes,
    reversible_histories_follow_the_recovered_lift next undo left a closes]
  exact ⟨fun h => orbit_has_exactly_four_distinct_labels next injective a closes retains h, congrArg _⟩

def rotateSix (x : Fin 6) : Fin 6 := x+1

theorem inverse_cancellation_and_parity_allow_six_steps :
    (∀ x : Fin 6, (rotateSix x) - 1 = x ∧ rotateSix (x-1) = x) ∧
      (∀ x : Fin 6, (rotateSix x).val % 2 ≠ x.val % 2) ∧
      advance rotateSix 2 0 ≠ 0 ∧ advance rotateSix 4 0 ≠ 0 := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro ⟨x,h⟩
    have values : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    rcases values with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
  · intro ⟨x,h⟩
    change ((x+1)%6)%2 ≠ x%2
    omega

#print axioms advance_add
#print axioms inverse_pair_cancels_in_any_continuation
#print axioms own_undo_forces_half_turn_collapse
#print axioms two_even_arrivals_force_four_step_closure
#print axioms recovered_orbit_intertwines_step
#print axioms recovered_orbit_intertwines_product
#print axioms orbit_has_exactly_four_distinct_labels
#print axioms closing_orbit_factors_all_forward_histories
#print axioms two_even_arrival_criterion_is_exact
#print axioms arrival_equality_is_exactly_mod_four
#print axioms reversible_histories_follow_the_recovered_lift
#print axioms reversible_arrivals_equal_iff_lifted_labels_equal
#print axioms inverse_cancellation_and_parity_allow_six_steps
end WitnessedDifference.ReturnOrbit

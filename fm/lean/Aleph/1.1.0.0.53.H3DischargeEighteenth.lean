/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeEighteenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
Eighteenth discharge.

Task: place a second letter past any bound `N`, count the writings of one
non-symmetric state under the two permutations of a two-element set, and match
one named round to the anchored cost.
Comparison class: injections of two name-places into `Nat`; the list
`[id, swap]`; the one-step images of the anchored start at term bound 3.
Cost measure: the second letter against `N`; the product of orbit length and
stabilizer length against the number of permutations; the BFS round against
the anchored cost `n + m - givenSize + 2 * destroyed`.

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
The anchored cost is the formula in `cost_anchored` (`bra` false: `givenSize = 3`).
Nat subtraction below is that integer formula once the sum meets `givenSize`.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeEighteenth

structure Inj where
  f0 : Nat
  f1 : Nat
  distinct : f0 ≠ f1

/-- For every bound `N` there is an injection whose second letter lies past `N`. -/
theorem letter_supply_unbounded (N : Nat) : ∃ w : Inj, N < w.f1 :=
  ⟨⟨0, N + 1, fun h => Nat.noConfusion h⟩, Nat.le.refl⟩

inductive Perm where
  | id
  | swap
  deriving DecidableEq

def applyPerm : Perm → Nat → Nat
  | .id, t => t
  | .swap, 0 => 1
  | .swap, 1 => 0
  | .swap, t => t

def act (p : Perm) (s : Nat × Nat) : Nat × Nat :=
  (applyPerm p s.1, applyPerm p s.2)

def perms : List Perm := [Perm.id, Perm.swap]

def nonsym : Nat × Nat := (0, 1)

def orbitList : List (Nat × Nat) :=
  perms.map fun p => act p nonsym

def stabList : List Perm :=
  perms.filter fun p => decide (act p nonsym = nonsym)

/-- Two permutations, one orbit of `(0, 1)`, stabilizer the identity.
The product of those lengths is the length of the permutation list. -/
theorem orbit_times_stab_on_two :
    perms = [Perm.id, Perm.swap] ∧
    orbitList = [(0, 1), (1, 0)] ∧
    stabList = [Perm.id] ∧
    orbitList.length * stabList.length = perms.length := by
  decide

inductive Change where
  | identify (x y : Nat)
  | remove (x y : Nat)
  | addTerm
  | addAssertion (x y : Nat)

structure St where
  n : Nat
  pairs : List (Nat × Nat)
  a : Nat
  b : Nat

def natEq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | x + 1, y + 1 => natEq x y

def natLt : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | x + 1, y + 1 => natLt x y

def pairEq (p q : Nat × Nat) : Bool :=
  match natEq p.1 q.1 with
  | false => false
  | true => natEq p.2 q.2

def hasPair : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => false
  | p :: rest, x, y => if pairEq p (x, y) then true else hasPair rest x y

def dropPair : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], _, _ => []
  | p :: rest, x, y =>
    if pairEq p (x, y) then dropPair rest x y else p :: dropPair rest x y

def below : Nat → List Nat
  | 0 => []
  | n + 1 => below n ++ [n]

def pairListEq : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | p :: ps, q :: qs =>
    match pairEq p q with
    | false => false
    | true => pairListEq ps qs

def stEq (s t : St) : Bool :=
  match natEq s.n t.n with
  | false => false
  | true =>
    match pairListEq s.pairs t.pairs with
    | false => false
    | true =>
      match natEq s.a t.a with
      | false => false
      | true => natEq s.b t.b

def hasSt : List St → St → Bool
  | [], _ => false
  | t :: rest, s => if stEq t s then true else hasSt rest s

def start : St := ⟨2, [(0, 1)], 0, 1⟩

def cleared : St := ⟨2, [], 0, 1⟩

def changes (s : St) : List Change :=
  let ids := (below s.n).flatMap fun x =>
    (below s.n).filterMap fun y =>
      if natLt x y then some (Change.identify x y) else none
  let rems := s.pairs.map fun xy => Change.remove xy.1 xy.2
  let adds := (below s.n).flatMap fun x =>
    (below s.n).filterMap fun y =>
      if hasPair s.pairs x y then none else some (Change.addAssertion x y)
  ids ++ rems ++ [Change.addTerm] ++ adds

def obstructed (s : St) : Change → Bool
  | .identify x y => hasPair s.pairs x y || hasPair s.pairs y x
  | .addAssertion x y => natEq x y
  | .remove _ _ => false
  | .addTerm => false

def perform (s : St) : Change → St
  | .addTerm => { s with n := s.n + 1 }
  | .remove x y => { s with pairs := dropPair s.pairs x y }
  | .addAssertion x y => { s with pairs := s.pairs ++ [(x, y)] }
  | .identify _ _ => s

def neighbors (s : St) (bound : Nat) : List St :=
  (changes s).filterMap fun c =>
    if obstructed s c then none
    else
      let out := perform s c
      if natLt bound out.n then none else some out

/-- Wave 0 is `start`. Wave 1 is one round of unobstructed changes inside `bound`. -/
def bfsRound (bound : Nat) (target : St) : Option Nat :=
  if stEq target start then some 0
  else if hasSt (neighbors start bound) target then some 1
  else none

def givenSize (bra : Bool) : Nat :=
  2 + if bra then 2 else 1

def initialCount (bra : Bool) : Nat :=
  if bra then 2 else 1

def destroyed (s : St) (bra : Bool) : Nat :=
  if natEq s.a s.b then
    1 + initialCount bra
  else
    let d0 := if hasPair s.pairs s.a s.b then 0 else 1
    let d1 := if bra && !(hasPair s.pairs s.b s.a) then 1 else 0
    d0 + d1

def costAnchored (s : St) (bra : Bool) : Nat :=
  s.n + s.pairs.length + 2 * destroyed s bra - givenSize bra

def clearedPath : List Change := [Change.remove 0 1]

/-- Lower bound.
Task: reach `cleared` from `start` inside term bound 3.
Comparison class: the one-step images of `start`.
Cost measure: BFS round against `costAnchored` with `bra` false.
The path is the single removal of `(0, 1)`. -/
theorem named_round_eq_cost :
    clearedPath = [Change.remove 0 1] ∧
      perform start (Change.remove 0 1) = cleared ∧
        bfsRound 3 cleared = some (costAnchored cleared false) :=
  ⟨rfl, ⟨rfl, rfl⟩⟩

theorem natEq_iff : ∀ (x y : Nat), natEq x y = true ↔ x = y
  | 0, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | 0, _ + 1 => by constructor <;> intro h <;> cases h
  | _ + 1, 0 => by constructor <;> intro h <;> cases h
  | x + 1, y + 1 => by
      simp only [natEq, natEq_iff x y, Nat.succ.injEq]

theorem natLt_iff : ∀ (x y : Nat), natLt x y = true ↔ x < y
  | _, 0 => by
      constructor
      · intro h; simp only [natLt] at h; cases h
      · intro h; exact absurd h (Nat.not_lt_zero _)
  | 0, y + 1 => ⟨fun _ => Nat.succ_pos y, fun _ => rfl⟩
  | x + 1, y + 1 => by
      simp only [natLt, natLt_iff x y]
      exact ⟨Nat.succ_lt_succ, Nat.lt_of_succ_lt_succ⟩

theorem pairEq_iff (p q : Nat × Nat) : pairEq p q = true ↔ p = q := by
  cases p with
  | mk p1 p2 =>
      cases q with
      | mk q1 q2 =>
          simp only [pairEq]
          cases h1 : natEq p1 q1 with
          | false =>
              constructor
              · intro h; cases h
              · intro hpq
                cases hpq
                have ht := (natEq_iff p1 p1).mpr rfl
                rw [h1] at ht
                cases ht
          | true =>
              have hp1 : p1 = q1 := (natEq_iff p1 q1).mp h1
              subst hp1
              rw [natEq_iff p2 q2]
              exact ⟨fun h => h ▸ rfl, fun h => (Prod.mk.inj h).2⟩

theorem hasPair_iff : ∀ (ps : List (Nat × Nat)) (x y : Nat),
    hasPair ps x y = true ↔ (x, y) ∈ ps
  | [], _, _ => by constructor <;> intro h <;> cases h
  | p :: rest, x, y => by
      simp only [hasPair]
      cases hp : pairEq p (x, y) with
      | true =>
          have hpeq : p = (x, y) := (pairEq_iff p (x, y)).mp hp
          subst hpeq
          exact ⟨fun _ => List.Mem.head _, fun _ => rfl⟩
      | false =>
          have hne : p ≠ (x, y) := fun heq => by
            have ht := (pairEq_iff p (x, y)).mpr heq
            rw [hp] at ht
            cases ht
          rw [if_neg (by decide), hasPair_iff rest x y]
          constructor
          · intro hmem; exact List.Mem.tail _ hmem
          · intro hmem
            cases hmem with
            | head => exact absurd rfl hne.symm
            | tail _ h' => exact h'

theorem pairListEq_iff : ∀ (ps qs : List (Nat × Nat)), pairListEq ps qs = true ↔ ps = qs
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => by constructor <;> intro h <;> cases h
  | _ :: _, [] => by constructor <;> intro h <;> cases h
  | p :: ps, q :: qs => by
      simp only [pairListEq]
      cases hp : pairEq p q with
      | false =>
          constructor
          · intro h; cases h
          · intro heq
            have hpq : p = q := (List.cons.inj heq).1
            have ht := (pairEq_iff p q).mpr hpq
            rw [hp] at ht
            cases ht
      | true =>
          have hpq : p = q := (pairEq_iff p q).mp hp
          subst hpq
          simp only [pairListEq_iff ps qs, List.cons.injEq, true_and]

theorem stEq_iff (s t : St) : stEq s t = true ↔ s = t := by
  cases s with
  | mk sn sp sa sb =>
      cases t with
      | mk tn tp ta tb =>
          simp only [stEq]
          cases hn : natEq sn tn with
          | false =>
              constructor
              · intro h; cases h
              · intro h; cases h; have ht := (natEq_iff sn sn).mpr rfl; rw [hn] at ht; cases ht
          | true =>
              have hne : sn = tn := (natEq_iff sn tn).mp hn
              subst hne
              cases hp : pairListEq sp tp with
              | false =>
                  constructor
                  · intro h; cases h
                  · intro h; cases h; have ht := (pairListEq_iff sp sp).mpr rfl; rw [hp] at ht; cases ht
              | true =>
                  have hpe : sp = tp := (pairListEq_iff sp tp).mp hp
                  subst hpe
                  cases ha : natEq sa ta with
                  | false =>
                      constructor
                      · intro h; cases h
                      · intro h; cases h; have ht := (natEq_iff sa sa).mpr rfl; rw [ha] at ht; cases ht
                  | true =>
                      have hae : sa = ta := (natEq_iff sa ta).mp ha
                      subst hae
                      rw [natEq_iff sb tb]
                      exact ⟨fun h => h ▸ rfl, fun h => (St.mk.inj h).2.2.2⟩

theorem hasSt_iff : ∀ (ss : List St) (s : St), hasSt ss s = true ↔ s ∈ ss
  | [], _ => by constructor <;> intro h <;> cases h
  | t :: rest, s => by
      simp only [hasSt]
      cases hst : stEq t s with
      | true =>
          have hteq : t = s := (stEq_iff t s).mp hst
          subst hteq
          exact ⟨fun _ => List.Mem.head _, fun _ => rfl⟩
      | false =>
          have hne : t ≠ s := fun heq => by
            have ht := (stEq_iff t s).mpr heq
            rw [hst] at ht
            cases ht
          rw [if_neg (by decide), hasSt_iff rest s]
          constructor
          · intro hmem; exact List.Mem.tail _ hmem
          · intro hmem
            cases hmem with
            | head => exact absurd rfl hne.symm
            | tail _ h' => exact h'

end WitnessedDifference.H3DischargeEighteenth

/-
Test civilization, slice 2: identity across presentations.

Two occurrences have their own closed participant carriers `Fin a` and
`Fin b`. A candidate identification is a partial map `f : Fin a → Option (Fin b)`
("this one there is that one here"). Its terms, which the parties must share
for it to have force, are listed explicitly:

* partial injection: no two participants are identified with one;
* a preservation list: a reported relation that must hold alike before and
  after (`Preserves`);
* an invariant key `κ` carried across (`KeyPreserving`);
* a changing feature with a stated update relation (`Continues`): requiring
  every feature to stay equal would forbid aging by stipulation.

Results:

* `key_injective_unique`: with an injective key at the later occurrence, two
  key-preserving identifications with the same domain are equal; the key decides
  the identification.
* `key_partial_injection`: a key-preserving map is a partial injection when the
  earlier key is injective.
* `mistaken_identity`: when two later participants share a key, two different
  key-preserving identifications exist; the key alone cannot decide.
* `false_account_refused`: a claimed continuation whose reported duration (40)
  disagrees with the common tally (2) fails `Continues`, though keys and
  relations are preserved.
* `honest_account_accepted`: the same identification with an agreeing duration
  passes every listed term.

Core Lean only; no imports. Not claimed: which keys or update relations a
civilization should adopt.
-/
set_option autoImplicit false

namespace CognitiveWarfare.TestCiv.IdentityAcrossPresentations

variable {a b : Nat}

def PartialInj (f : Fin a → Option (Fin b)) : Prop :=
  ∀ x y z, f x = some z → f y = some z → x = y

def KeyPreserving {K : Type} (κa : Fin a → K) (κb : Fin b → K)
    (f : Fin a → Option (Fin b)) : Prop :=
  ∀ x y, f x = some y → κb y = κa x

def Preserves (Ra : Fin a → Fin a → Bool) (Rb : Fin b → Fin b → Bool)
    (f : Fin a → Option (Fin b)) : Prop :=
  ∀ x y x' y', f x = some x' → f y = some y' → Ra x y = Rb x' y'

/-- A changing feature `α` with a stated update relation `U before after`. -/
def Continues (αa : Fin a → Int) (αb : Fin b → Int) (U : Int → Int → Bool)
    (f : Fin a → Option (Fin b)) : Prop :=
  ∀ x y, f x = some y → U (αa x) (αb y) = true

def SameDomain (f g : Fin a → Option (Fin b)) : Prop :=
  ∀ x, (f x).isSome = (g x).isSome

theorem key_injective_unique {K : Type} (κa : Fin a → K) (κb : Fin b → K)
    (hκ : ∀ y y', κb y = κb y' → y = y') (f g : Fin a → Option (Fin b))
    (hf : KeyPreserving κa κb f) (hg : KeyPreserving κa κb g)
    (hd : SameDomain f g) : ∀ x, f x = g x := by
  intro x
  have hdx := hd x
  cases hfx : f x with
  | none =>
    cases hgx : g x with
    | none => rfl
    | some y' => rw [hfx, hgx] at hdx; simp at hdx
  | some y =>
    cases hgx : g x with
    | none => rw [hfx, hgx] at hdx; simp at hdx
    | some y' =>
      have h1 := hf x y hfx
      have h2 := hg x y' hgx
      rw [hκ y y' (h1.trans h2.symm)]

theorem key_partial_injection {K : Type} (κa : Fin a → K) (κb : Fin b → K)
    (hκ : ∀ x x', κa x = κa x' → x = x') (f : Fin a → Option (Fin b))
    (hf : KeyPreserving κa κb f) : PartialInj f := by
  intro x y z hx hy
  exact hκ x y ((hf x z hx).symm.trans (hf y z hy))

/-! ## Fixtures: the reunion -/

/-- At departure: participant 0 is the astronaut (key 7), 1 is the one who
stays (key 3). At the reunion: 0 is the one who stayed (key 3), 1 is the
returning astronaut (key 7). -/
def keyDepart : Fin 2 → Nat := fun x => if x.val = 0 then 7 else 3
def keyReunion : Fin 2 → Nat := fun x => if x.val = 0 then 3 else 7
def ident : Fin 2 → Option (Fin 2) := fun x => some (if x.val = 0 then 1 else 0)

/-- Reported relation kept on the list: "x and y are partners". -/
def partners : Fin 2 → Fin 2 → Bool := fun x y => x != y

/-- Ages at departure (30, 30); the update relation: the later age is the
earlier one plus the common tally of the passage. -/
def ageDepart : Fin 2 → Int := fun _ => 30
def updateBy (t : Int) : Int → Int → Bool := fun u v => v == u + t

/-- Claimed reunion ages: the astronaut reports 70 (forty years), the one who
stayed 32. -/
def ageReunion : Fin 2 → Int := fun x => if x.val = 0 then 32 else 70

theorem reunion_terms_hold :
    PartialInj ident ∧ KeyPreserving keyDepart keyReunion ident ∧
    Preserves partners partners ident := by
  unfold PartialInj KeyPreserving Preserves; decide

/-- A single common tally of 2 cannot carry both reported continuations: the
astronaut's forty-year account fails `Continues`. -/
theorem false_account_refused :
    ¬ Continues ageDepart ageReunion (updateBy 2) ident := by
  unfold Continues; decide

/-- Per-participant tallies (2 for the one who stayed, 40 for the astronaut)
accept both continuations; the comparison between them is the extra datum. -/
def ageTally : Fin 2 → Int := fun y => if y.val = 0 then 2 else 40
def ContinuesBy (αa : Fin a → Int) (αb : Fin b → Int) (t : Fin b → Int)
    (f : Fin a → Option (Fin b)) : Prop :=
  ∀ x y, f x = some y → αb y = αa x + t y

theorem honest_account_accepted :
    ContinuesBy ageDepart ageReunion ageTally ident := by
  unfold ContinuesBy; decide

/-- Mistaken identity: at a reunion with two participants who share the
astronaut's key, both choices preserve the key and the domain, yet differ. -/
def keyCrowd : Fin 3 → Nat := fun y => if y.val = 0 then 3 else 7
def pickA : Fin 2 → Option (Fin 3) := fun x => some (if x.val = 0 then 1 else 0)
def pickB : Fin 2 → Option (Fin 3) := fun x => some (if x.val = 0 then 2 else 0)

theorem mistaken_identity :
    KeyPreserving keyDepart keyCrowd pickA ∧ KeyPreserving keyDepart keyCrowd pickB ∧
    SameDomain pickA pickB ∧ pickA ⟨0, by decide⟩ ≠ pickB ⟨0, by decide⟩ := by
  unfold KeyPreserving SameDomain; decide

end CognitiveWarfare.TestCiv.IdentityAcrossPresentations

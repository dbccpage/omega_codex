/-!
Two-actor obstruction costs on a finite `Bool` profile, an exact potential,
and the pure Nash status of the two constant profiles.
`true` restates the trust row and `false` restates the doubt row.
AuthorityEffect: None.
Terms: each actor's cost depends only on the shared profile; an exact potential
equates a unilateral cost change with the potential change; a profile is Nash
when no unilateral `Bool` change lowers that actor's cost.
DAG section: aleph:sec_15.
This file restates aleph_001.lean lines 10676-10788.
-/

namespace Aleph.PotentialGame

/-- Finite two-actor profile. Each coordinate is a `Bool` belief. -/
abbrev Profile : Type := Fin 2 → Bool

/-- Replace actor `i`'s belief and leave the other coordinate unchanged. -/
def updateProfile (p : Profile) (i : Fin 2) (b : Bool) : Profile :=
  fun j => if j = i then b else p j

/-- The other actor in a two-actor profile. -/
def otherActor (i : Fin 2) : Fin 2 :=
  if i.val = 0 then 1 else 0

/-- No unilateral `Bool` change lowers that actor's cost. -/
def IsNashEquilibrium (cost : Fin 2 → Profile → Nat) (p : Profile) : Prop :=
  ∀ (i : Fin 2) (b : Bool), cost i p ≤ cost i (updateProfile p i b)

/-- Unilateral cost change and potential change add to the same total. -/
def IsExactPotentialGame (cost : Fin 2 → Profile → Nat)
    (Φ : Profile → Nat) : Prop :=
  ∀ (i : Fin 2) (p : Profile) (b : Bool),
    cost i (updateProfile p i b) + Φ p =
      cost i p + Φ (updateProfile p i b)

/-- A unilateral minimizer of an exact potential is a pure Nash profile. -/
theorem potential_min_is_nash
    {cost : Fin 2 → Profile → Nat} {Φ : Profile → Nat}
    (hpot : IsExactPotentialGame cost Φ) {p : Profile}
    (hmin : ∀ (i : Fin 2) (b : Bool), Φ p ≤ Φ (updateProfile p i b)) :
    IsNashEquilibrium cost p := by
  intro i b
  have heq : cost i (updateProfile p i b) + Φ p =
      cost i p + Φ (updateProfile p i b) := hpot i p b
  have hle : Φ p ≤ Φ (updateProfile p i b) := hmin i b
  have hsumLeft : cost i p + Φ p ≤ cost i p + Φ (updateProfile p i b) :=
    Nat.add_le_add_left hle (cost i p)
  have hsum : cost i p + Φ p ≤ cost i (updateProfile p i b) + Φ p := by
    simpa [← heq] using hsumLeft
  exact Nat.le_of_add_le_add_right hsum

/-- Both `true` costs `0`; lone `true` costs `6`; `false` costs `4`. -/
def coordCost (i : Fin 2) (p : Profile) : Nat :=
  match p i, p (otherActor i) with
  | true, true => 0
  | true, false => 6
  | false, true => 4
  | false, false => 4

/-- Coordination potential for the two-actor `Bool` cost. -/
def coordPotential (p : Profile) : Nat :=
  match p 0, p 1 with
  | true, true => 0
  | true, false => 4
  | false, true => 4
  | false, false => 2

/-- `coordPotential` is an exact potential for `coordCost`. -/
theorem coord_is_exact_potential :
    IsExactPotentialGame coordCost coordPotential := by
  intro i p b
  have hval : i.val = 0 ∨ i.val = 1 := by omega
  cases hval with
  | inl h =>
    have hi : i = 0 := Fin.eq_of_val_eq h
    cases hp0 : p 0 <;> cases hp1 : p 1 <;> cases b <;>
      simp [coordCost, coordPotential, updateProfile, otherActor, hi, hp0, hp1]
  | inr h =>
    have hi : i = 1 := Fin.eq_of_val_eq h
    cases hp0 : p 0 <;> cases hp1 : p 1 <;> cases b <;>
      simp [coordCost, coordPotential, updateProfile, otherActor, hi, hp0, hp1]

/-- Both actors hold `true`. -/
def allTrust : Profile := fun _ => true

/-- Both actors hold `false`. -/
def allDoubt : Profile := fun _ => false

theorem allTrust_is_nash : IsNashEquilibrium coordCost allTrust := by
  intro i b
  have hval : i.val = 0 ∨ i.val = 1 := by omega
  cases hval with
  | inl h =>
    have hi : i = 0 := Fin.eq_of_val_eq h
    cases b <;> simp [coordCost, allTrust, updateProfile, otherActor, hi]
  | inr h =>
    have hi : i = 1 := Fin.eq_of_val_eq h
    cases b <;> simp [coordCost, allTrust, updateProfile, otherActor, hi]

theorem allDoubt_is_nash : IsNashEquilibrium coordCost allDoubt := by
  intro i b
  have hval : i.val = 0 ∨ i.val = 1 := by omega
  cases hval with
  | inl h =>
    have hi : i = 0 := Fin.eq_of_val_eq h
    cases b <;> simp [coordCost, allDoubt, updateProfile, otherActor, hi]
  | inr h =>
    have hi : i = 1 := Fin.eq_of_val_eq h
    cases b <;> simp [coordCost, allDoubt, updateProfile, otherActor, hi]

end Aleph.PotentialGame

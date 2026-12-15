/-!
Support counting for §5.10.4.

A one-site or two-site interaction contributes `κ` times its support size to
the row of its own sites, and zero outside that support. That contribution is
at most twice the incident strength. Twice a uniform incident bound `g` is the
arithmetic input `4g` to a series whose velocity is twice its row bound.

The walk series remains `LocalityLean.LocalGenerators.sum_siteMatrix_le` and
`BoundedGeometry.v = 2 * M`. This file does not import LocalityLean.
AuthorityEffect: None.
-/

namespace IncidentNormBridge

inductive Support where
  | one (u : Nat)
  | two (u v : Nat)

def Support.card : Support → Nat
  | .one _ => 1
  | .two u v => if u = v then 1 else 2

def Support.contains (s : Support) (x : Nat) : Bool :=
  match s with
  | .one u => x == u
  | .two u v => x == u || x == v

theorem Support.card_le_two (s : Support) : s.card ≤ 2 := by
  cases s with
  | one _ => simp [Support.card]
  | two u v =>
      by_cases h : u = v
      · simp [Support.card, h]
      · simp [Support.card, h]

def entry (s : Support) (kappa u v : Nat) : Nat :=
  if s.contains u && s.contains v then kappa else 0

theorem entry_outside (s : Support) (kappa u v : Nat)
    (hv : s.contains v = false) : entry s kappa u v = 0 := by
  simp [entry, hv]

theorem one_row (u kappa a : Nat) :
    entry (.one u) kappa a u =
      if Support.contains (.one u) a then kappa * Support.card (.one u) else 0 := by
  simp [entry, Support.contains, Support.card, beq_iff_eq]

theorem two_row (u v kappa a : Nat) (huv : u ≠ v) :
    entry (.two u v) kappa a u + entry (.two u v) kappa a v =
      if Support.contains (.two u v) a then kappa * Support.card (.two u v) else 0 := by
  have htwice : kappa + kappa = kappa * 2 := by
    rw [Nat.mul_comm]
    exact (Nat.two_mul kappa).symm
  by_cases ha : a = u
  · subst ha
    simp [entry, Support.contains, Support.card, huv, htwice]
  · by_cases hb : a = v
    · subst hb
      simp [entry, Support.contains, Support.card, huv, htwice]
    · simp [entry, Support.contains, ha, hb]

structure Term where
  support : Support
  kappa : Nat

def incident (t : Term) (u : Nat) : Nat :=
  if t.support.contains u then t.kappa else 0

def rowOnSupport (t : Term) (u : Nat) : Nat :=
  if t.support.contains u then t.kappa * t.support.card else 0

theorem rowOnSupport_le_two_incident (t : Term) (u : Nat) :
    rowOnSupport t u ≤ 2 * incident t u := by
  cases t with
  | mk support kappa =>
      have hc := Support.card_le_two support
      by_cases h : support.contains u = true
      · have hmul : kappa * support.card ≤ kappa * 2 := Nat.mul_le_mul_left kappa hc
        simp only [rowOnSupport, incident, h]
        exact Nat.le_trans hmul (Nat.le_of_eq (Nat.mul_comm kappa 2))
      · have hf : support.contains u = false := by
          cases h' : support.contains u
          · rfl
          · exact absurd h' h
        simp [rowOnSupport, incident, hf]

def incidentSum : List Term → Nat → Nat
  | [], _ => 0
  | t :: rest, u => incident t u + incidentSum rest u

def rowSum : List Term → Nat → Nat
  | [], _ => 0
  | t :: rest, u => rowOnSupport t u + rowSum rest u

theorem rowSum_le_two_incident (terms : List Term) (u : Nat) :
    rowSum terms u ≤ 2 * incidentSum terms u := by
  induction terms with
  | nil => simp [rowSum, incidentSum]
  | cons t rest ih =>
      have ht := rowOnSupport_le_two_incident t u
      simp only [rowSum, incidentSum]
      omega

theorem rowSum_le_two_g (terms : List Term) (g u : Nat)
    (hg : incidentSum terms u ≤ g) : rowSum terms u ≤ 2 * g :=
  Nat.le_trans (rowSum_le_two_incident terms u) (Nat.mul_le_mul_left 2 hg)

theorem four_g (g : Nat) : 2 * (2 * g) = 4 * g := by
  rw [← Nat.mul_assoc]

end IncidentNormBridge

import Aleph.«1.2.0.0.29.IncidenceIdentity»

/-! Occupant budgets for the locally distinct incidences of IncidenceIdentity. -/
set_option autoImplicit false

namespace OmegaCodex.IncidenceBudgets

open IncidenceIdentity

universe u

/-- The quotient's incompatibility graph joins the classes that must receive
different occupants because they meet at one incidence. -/
def Incompatible {I : Type u} (links : Pole I → Pole I → Prop)
    (p q : QuotientOccupants links) : Prop :=
  ∃ i, (p = quotientFill links (i, false) ∧ q = quotientFill links (i, true)) ∨
    (q = quotientFill links (i, false) ∧ p = quotientFill links (i, true))

/-- The exact finite budget problem is coloring the quotient graph.
A loop makes both sides uninhabitable. Unused colors are allowed. -/
theorem occupant_budget_iff_coloring {I : Type u} (links : Pole I → Pole I → Prop)
    (k : Nat) :
    (∃ fill : Pole I → Fin k, LocallyDistinct fill ∧ RespectsLinks links fill) ↔
      ∃ color : QuotientOccupants links → Fin k,
        ∀ p q, Incompatible links p q → color p ≠ color q := by
  constructor
  · rintro ⟨fill, localDistinct, respects⟩
    obtain ⟨color, agrees, _⟩ := quotient_factorization fill respects
    refine ⟨color, ?_⟩
    rintro p q ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simpa only [agrees] using localDistinct i
    · simpa only [agrees] using Ne.symm (localDistinct i)
  · rintro ⟨color, proper⟩
    exact ⟨fun p => color (quotientFill links p),
      fun i => proper _ _ ⟨i, Or.inl ⟨rfl, rfl⟩⟩,
      fun {_ _} h => congrArg color (quotient_fill_respects links h)⟩

/-- The declared links are edges of a parity graph on incidences. Identifying
the poles a and b requires the two incidence orientations to differ by a xor b. -/
inductive ParityWalk {I : Type u} (links : Pole I → Pole I → Prop) :
    I → I → Bool → Prop where
  | nil (i : I) : ParityWalk links i i false
  | link {i j : I} {a b : Bool} : links (i, a) (j, b) → ParityWalk links i j (a ^^ b)
  | reverse {i j : I} {s : Bool} : ParityWalk links i j s → ParityWalk links j i s
  | append {i j k : I} {s t : Bool} : ParityWalk links i j s →
      ParityWalk links j k t → ParityWalk links i k (s ^^ t)

private theorem oriented {I : Type u} (fill : Pole I → Bool)
    (distinct : LocallyDistinct fill) (i : I) (a : Bool) :
    fill (i, a) = (fill (i, false) ^^ a) := by
  cases a
  · simp
  · have h := distinct i
    cases h₀ : fill (i, false) <;> cases h₁ : fill (i, true) <;> simp_all

private theorem link_parity {a b x y : Bool} :
    (x ^^ a) = (y ^^ b) ↔ (x ^^ y) = (a ^^ b) := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

private theorem walk_parity {I : Type u} {links : Pole I → Pole I → Prop}
    {fill : Pole I → Bool} (distinct : LocallyDistinct fill) (respects : RespectsLinks links fill)
    {i j : I} {s : Bool} (w : ParityWalk links i j s) :
    (fill (i, false) ^^ fill (j, false)) = s := by
  induction w with
  | nil i => simp
  | @link i j a b h =>
    have e := respects h
    rw [oriented fill distinct i a, oriented fill distinct j b] at e
    exact link_parity.mp e
  | reverse _ ih => rw [Bool.xor_comm, ih]
  | @append i j k s t _ _ ih₁ ih₂ =>
    rw [← ih₁, ← ih₂]
    cases fill (i, false) <;> cases fill (j, false) <;> cases fill (k, false) <;> decide

/-- For a rooted connected parity graph, absence of odd closed walks is
necessary and sufficient for a two-occupant filling. The orientation function
uses a supplied decision procedure for odd reachability from the root. -/
theorem two_occupants_iff_no_odd_closed_walk {I : Type u} (links : Pole I → Pole I → Prop)
    (root : I) (connected : ∀ i, ∃ s, ParityWalk links root i s)
    [decOdd : DecidablePred (fun i => ParityWalk links root i true)] :
    (∃ fill : Pole I → Bool, LocallyDistinct fill ∧ RespectsLinks links fill) ↔
      ∀ i, ¬ ParityWalk links i i true := by
  constructor
  · rintro ⟨fill, distinct, respects⟩ i odd
    simpa using walk_parity distinct respects odd
  · intro noOdd
    let orientation : I → Bool := fun i => @decide (ParityWalk links root i true) (decOdd i)
    have agrees (i : I) (s : Bool) (w : ParityWalk links root i s) : orientation i = s := by
      cases s
      · apply decide_eq_false
        intro odd
        exact noOdd root (ParityWalk.append odd (ParityWalk.reverse w))
      · exact decide_eq_true w
    refine ⟨fun p => orientation p.1 ^^ p.2, ?_, ?_⟩
    · intro i
      change (orientation i ^^ false) ≠ (orientation i ^^ true)
      cases orientation i <;> decide
    · rintro ⟨i,a⟩ ⟨j,b⟩ h
      obtain ⟨s, w⟩ := connected i
      have e₁ := agrees i s w
      have e₂ := agrees j (s ^^ (a ^^ b)) (ParityWalk.append w (ParityWalk.link h))
      change (orientation i ^^ a) = (orientation j ^^ b)
      rw [e₁, e₂]
      cases s <;> cases a <;> cases b <;> decide

private def poleIndex {n : Nat} (p : Pole (Fin n)) : Nat :=
  2 * p.1.val + if p.2 then 1 else 0

private def boundedFill {n k : Nat} (lower : 2 ≤ k) (p : Pole (Fin n)) : Fin k :=
  if h : poleIndex p < k then ⟨poleIndex p, h⟩
  else ⟨if p.2 then 1 else 0, by cases p.2 <;> simp <;> omega⟩

/-- Every budget from two through twice the incidence count can be used
exactly when no cross-incidence links are prescribed. In particular the local
two-occupant condition gives no constant global upper bound. -/
theorem unlinked_realizes_every_budget (n k : Nat) (lower : 2 ≤ k) (upper : k ≤ 2 * n) :
    ∃ fill : Pole (Fin n) → Fin k, LocallyDistinct fill ∧
      ∀ c : Fin k, ∃ p, fill p = c := by
  refine ⟨boundedFill lower, ?_, ?_⟩
  · intro i h
    have e := congrArg Fin.val h
    change (if h : poleIndex (i, false) < k then
        (⟨poleIndex (i, false), h⟩ : Fin k) else ⟨0, by omega⟩).val =
      (if h : poleIndex (i, true) < k then
        (⟨poleIndex (i, true), h⟩ : Fin k) else ⟨1, by omega⟩).val at e
    change (if h : 2 * i.val < k then (⟨2 * i.val, h⟩ : Fin k) else ⟨0, by omega⟩).val =
      (if h : 2 * i.val + 1 < k then (⟨2 * i.val + 1, h⟩ : Fin k) else ⟨1, by omega⟩).val at e
    by_cases hf : 2 * i.val < k
    · rw [dif_pos hf] at e
      by_cases ht : 2 * i.val + 1 < k
      · rw [dif_pos ht] at e
        change 2 * i.val = 2 * i.val + 1 at e
        omega
      · rw [dif_neg ht] at e
        change 2 * i.val = 1 at e
        omega
    · have ht : ¬ 2 * i.val + 1 < k := by omega
      rw [dif_neg hf, dif_neg ht] at e
      exact Nat.noConfusion e
  · intro c
    let i : Fin n := ⟨c.val / 2, by have := c.isLt; omega⟩
    let p : Pole (Fin n) := (i, c.val % 2 == 1)
    have h : poleIndex p = c.val := by
      have hmod : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
      change 2 * (c.val / 2) + (if c.val % 2 == 1 then 1 else 0) = c.val
      rcases hmod with h₀ | h₁
      · rw [h₀]
        change 2 * (c.val / 2) + 0 = c.val
        omega
      · rw [h₁]
        change 2 * (c.val / 2) + 1 = c.val
        omega
    have hp : poleIndex p < k := by rw [h]; exact c.isLt
    refine ⟨p, Fin.ext ?_⟩
    unfold boundedFill
    rw [dif_pos hp]
    exact h

end OmegaCodex.IncidenceBudgets

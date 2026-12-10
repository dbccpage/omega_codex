/-!
`Aleph.ANA002.Learner.Listing` defines pair enumeration on a finite listing, a filter-length
comparison, and the obstruction count after one learn step.

`pairsWith` lists ordered pairs drawn from two carriers. `obstructions` counts
pairs on a `Listing` window whose active mark is set. `learn` drops the step
pair from that record and keeps every other recorded pair, so the count does not rise.

AuthorityEffect: None.
Results hold on the listing window, the active pairs in `Obstruction`, and the step pair.
DAG section: aleph:sec_6.
This file restates aleph_001.lean lines 9034-9173.
-/

namespace Aleph.ANA002.Learner.Listing

variable {H : Type}

/-- Ordered pairs, first component from `V` and second from `W`, in `foldr` order. -/
def pairsWith (V W : List H) : List (H × H) :=
  V.foldr (fun a acc => W.map (fun b => (a, b)) ++ acc) []

theorem pairsWith_cons (v : H) (vs W : List H) :
    pairsWith (v :: vs) W = W.map (fun b => (v, b)) ++ pairsWith vs W := rfl

theorem mem_pairsWith {V W : List H} {a b : H} (ha : a ∈ V) (hb : b ∈ W) :
    (a, b) ∈ pairsWith V W := by
  induction V with
  | nil => nomatch ha
  | cons v vs ih =>
    rw [pairsWith_cons]
    cases ha with
    | head => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨b, hb, rfl⟩))
    | tail _ h => exact List.mem_append.mpr (Or.inr (ih h))

theorem filter_length_le {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, q x = true → p x = true) →
      (l.filter q).length ≤ (l.filter p).length
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have ih := filter_length_le p q xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx : q x = true → p x = true := h x (List.Mem.head xs)
    cases hq : q x with
    | false =>
      cases hp : p x with
      | false => simp only [List.filter_cons, hq, hp]; exact ih
      | true => simp only [List.filter_cons, hq, hp]; simp; omega
    | true =>
      have hpx : p x = true := hx hq
      simp only [List.filter_cons, hq, hpx]; simp; omega

/-- Window the obstruction count reads. -/
structure Listing (H : Type) where
  window : List H

/-- Recorded active pairs. Membership is an obstruction on the window. -/
structure Obstruction (H : Type) where
  activePairs : List (H × H)

def Mistake (σ : Obstruction H) (a b : H) : Prop :=
  (a, b) ∈ σ.activePairs

variable [DecidableEq H]

/-- Drop `e` from the active record. Other pairs stay. -/
def learn (σ : Obstruction H) (e : H × H) : Obstruction H where
  activePairs := σ.activePairs.filter (fun d => decide (d ≠ e))

theorem learn_no_new_mistake (σ : Obstruction H) (e : H × H) {a b : H}
    (h : Mistake (learn σ e) a b) : Mistake σ a b := by
  simp only [Mistake, learn] at h
  exact (List.mem_filter.mp h).1

/-- Active pairs among the ordered pairs of the window. -/
def obstructions [DecidableEq H] (L : Listing H) (σ : Obstruction H) : Nat :=
  ((pairsWith L.window L.window).filter (fun d => decide (d ∈ σ.activePairs))).length

theorem obstructions_learn_le [DecidableEq H] (L : Listing H) (σ : Obstruction H)
    (e : H × H) : obstructions L (learn σ e) ≤ obstructions L σ :=
  filter_length_le _ _ _ (fun _ _ hq => by
    have hmem : _ ∈ (learn σ e).activePairs := of_decide_eq_true hq
    simp only [learn] at hmem
    exact decide_eq_true (List.mem_filter.mp hmem).1)

end Aleph.ANA002.Learner.Listing

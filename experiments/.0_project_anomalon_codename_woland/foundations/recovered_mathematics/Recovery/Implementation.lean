import Recovery.Stabilization

/-! CM_op, F388, FL192, FL199, FL209, FL212 and FL223 from the GLM recovery. -/
namespace Recovered.Implementation
open Stabilization

/-- FL192. Agreement on one orbit does not fix the map. -/
theorem trace_not_map :
    let f : Fin 3 → Fin 3 := fun x => if x ≤ 1 then 1 else 2
    let g : Fin 3 → Fin 3 := fun x => if x ≤ 1 then 1 else 0
    (∀ n : Nat, n.repeat f 0 = n.repeat g 0) ∧ f 2 ≠ g 2 := by
  intro f g
  refine ⟨fun n => ?_, by decide⟩
  have : n.repeat f 0 = n.repeat g 0 ∧ n.repeat f 0 ≤ 1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      show f (n.repeat f 0) = g (n.repeat g 0) ∧ f (n.repeat f 0) ≤ 1
      rw [← ih.1]
      have := ih.2
      revert this
      generalize n.repeat f 0 = x
      revert x
      decide
  exact this.1

/-- FL209. One commuting square and a section carry every iterate. -/
theorem transport {A P : Type u} (α : A → P) (e : P → A) (R : A → A) (T : P → P)
    (sec : ∀ x, α (e x) = x) (sq : ∀ a, α (R a) = T (α a)) (x : P) (n : Nat) :
    α (n.repeat R (e x)) = n.repeat T x := by
  induction n with
  | zero => exact sec x
  | succ n ih => exact (sq _).trans (congrArg T ih)

/-- FL212. No sequence of the two moves reveals which dynamics is present when the
readout is constant. -/
theorem hidden {A S : Type} {O : Type} (T T' : A → S → S) (out : S → O)
    (const : ∀ s s', out s = out s') (w : List A) (s : S) :
    out (run T w s) = out (run T' w s) := const _ _

/-- FL199. The step is a bijection that stores w and answers w and x. -/
theorem reversible_learning :
    let L := fun (e, s, x, y) => (e, s ^^ e, x, y ^^ ((s ^^ e) && x))
    let M := fun (e, s, x, y) => (e, s ^^ e, x, y ^^ (s && x))
    (∀ e s x y : Bool, M (L (e, s, x, y)) = (e, s, x, y) ∧ L (M (e, s, x, y)) = (e, s, x, y)) ∧
      ∀ w x, L (w, false, x, false) = (w, w, x, w && x) := by decide

/-- CM_op and F388. A report that merges two states whose successors it separates
has no induced update, even with every other demand constant. -/
theorem static_not_operational :
    let next := fun (_ : Unit) (h : Fin 4) => if h = 0 then (2 : Fin 4) else if h = 1 then 3 else h
    let p := fun h : Fin 4 => if h ≤ 1 then (0 : Fin 4) else h
    p 0 = p 1 ∧ ¬ ∃ f : Unit → Fin 4 → Fin 4, ∀ a x, f a (p x) = p (next a x) := by
  intro next p
  refine ⟨rfl, fun h => ?_⟩
  exact absurd ((induced_iff next p).mp h 0 1 rfl ()) (by decide)

def Future {α : Type u} {β : Type v} (D : List α → β) (h k : List α) :=
  ∀ u, D (h ++ u) = D (k ++ u)

/-- FL223, with maximality. Every right congruence that decides D refines it. -/
theorem future {α : Type u} {β : Type v} (D : List α → β) :
    (∀ h k v, Future D h k → Future D (h ++ v) (k ++ v)) ∧
      ∀ E : List α → List α → Prop, (∀ h k v, E h k → E (h ++ v) (k ++ v)) →
        (∀ h k, E h k → D h = D k) → ∀ h k, E h k → Future D h k :=
  ⟨fun h k v e u => by simpa [List.append_assoc] using e (v ++ u),
   fun _ c d h k e u => d _ _ (c h k u e)⟩

end Recovered.Implementation

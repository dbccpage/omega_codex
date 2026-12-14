import WolandErasure.Search
namespace Erasure.Boundary
inductive Status where | absent | positive | negative | prohibited | clash
open Status
def read : Status → Bool × Bool
  | absent => (false,false)
  | positive => (true,false)
  | negative | prohibited => (false,true)
  | clash => (true,true)
def add : Status → Status
  | absent | positive => positive
  | negative | clash => clash
  | prohibited => prohibited
def view (s : Status) := (read s, read (add s))
theorem five {s t : Status} (h : view s = view t) : s = t := by
  cases s <;> cases t <;> simp_all [view,read,add]
theorem noScalar (f : Nat × Nat → Nat)
    (reflect : ∀ x y, f x ≤ f y → x.1 ≤ y.1 ∧ x.2 ≤ y.2) : False := by
  rcases Nat.le_total (f (0,1)) (f (1,0)) with h|h
  · exact Nat.not_succ_le_zero 0 (reflect _ _ h).2
  · exact Nat.not_succ_le_zero 0 (reflect _ _ h).1
def switcher : Machine Bool Unit Bool where
  run _ m := m
  enabled _ m := m = true
  retain _ _ := True
  goal _ selected := selected = true
theorem replaceWitness : History switcher false [((), true)] true :=
  .next (t := true) ⟨Bool.false_ne_true,rfl,rfl,True.intro,rfl⟩ (.stop _)
end Erasure.Boundary

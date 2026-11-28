import Std

namespace ComputationReview.CircuitLengths

structure Gate where
  op : Bool → Bool → Bool
  left : Nat
  right : Nat

def wires (input : List Bool) (c : List Gate) :=
  c.foldl (fun w g => w ++ [g.op (w.getD g.left false) (w.getD g.right false)]) input

def eval (c : List Gate) (x : List Bool) := (wires x c).getLastD false

def live : Nat → List Gate → Prop
  | _, [] => True
  | n, g :: gs => g.left < n ∧ g.right < n ∧ live (n+1) gs

def on (n s : Nat) : Prop :=
  ∃ c : List Gate, live n c ∧ c.length ≤ s ∧
    ∀ x : List Bool, x.length = n → eval c x = true

def alwaysTrue : Gate := ⟨fun _ _ => true, 0, 0⟩

theorem constant_accepts (x : List Bool) : eval [alwaysTrue] x = true := by
  simp [eval, wires, alwaysTrue]

theorem live_empty {c : List Gate} (h : live 0 c) : c = [] := by
  cases c with
  | nil => rfl
  | cons g gs => exact False.elim (Nat.not_lt_zero _ h.1)

theorem zero_impossible (s : Nat) : ¬on 0 s := by
  rintro ⟨c, hc, _, he⟩
  have eq := live_empty hc
  subst c
  have h := he [] rfl
  cases h

theorem positive_circuit {n : Nat} (h : 0 < n) : on n 1 :=
  ⟨[alwaysTrue], ⟨h, h, trivial⟩, Nat.le_refl 1, fun x _ => constant_accepts x⟩

theorem strict_tail_only :
    (∀ n, 1 ≤ n → on n (1*(n+1))) ∧ ¬∃ c, ∀ n, on n (c*(n+1)) := by
  constructor
  · intro n h
    exact ⟨[alwaysTrue], ⟨h, h, trivial⟩, by simp, fun x _ => constant_accepts x⟩
  · rintro ⟨c,h⟩
    exact zero_impossible _ (h 0)

abbrev MonotoneBudget (fits : Nat → Nat → Prop) :=
  ∀ n a b, a ≤ b → fits n a → fits n b

private theorem bounded_prefix {fits : Nat → Nat → Prop} (mono : MonotoneBudget fits)
    (finite : ∀ n, ∃ s, fits n s) (N : Nat) : ∃ b, ∀ n, n < N → fits n b := by
  induction N with
  | zero => exact ⟨0, fun n h => False.elim (Nat.not_lt_zero n h)⟩
  | succ N ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := finite N
    refine ⟨max a b, fun n h => ?_⟩
    by_cases small : n < N
    · exact mono n _ _ (Nat.le_max_left _ _) (ha n small)
    · have eq : n = N := by omega
      subst n
      exact mono N _ _ (Nat.le_max_right _ _) hb

theorem absorb_prefix {fits : Nat → Nat → Prop} (mono : MonotoneBudget fits)
    (finite : ∀ n, ∃ s, fits n s) (c N : Nat)
    (tail : ∀ n, N ≤ n → fits n (c*(n+1))) : ∃ k, ∀ n, fits n (k*(n+1)) := by
  obtain ⟨b,hb⟩ := bounded_prefix mono finite N
  refine ⟨max b c, fun n => ?_⟩
  by_cases h : N ≤ n
  · exact mono n _ _ (Nat.mul_le_mul_right _ (Nat.le_max_right b c)) (tail n h)
  · have le : b ≤ max b c * (n+1) :=
      Nat.le_trans (Nat.le_max_left b c) (Nat.le_mul_of_pos_right _ (by omega))
    exact mono n _ _ le (hb n (by omega))

theorem infinitely_often {fits : Nat → Nat → Prop} (mono : MonotoneBudget fits)
    (finite : ∀ n, ∃ s, fits n s) (noGlobal : ¬∃ k, ∀ n, fits n (k*(n+1)))
    (c N : Nat) : ∃ n, N ≤ n ∧ ¬fits n (c*(n+1)) := by
  apply Classical.byContradiction
  intro h
  apply noGlobal (absorb_prefix mono finite c N ?_)
  intro n hn
  exact Classical.byContradiction (fun bad => h ⟨n, hn, bad⟩)

end ComputationReview.CircuitLengths

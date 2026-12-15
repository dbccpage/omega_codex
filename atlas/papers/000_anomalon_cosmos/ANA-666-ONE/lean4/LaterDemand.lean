import Init

/-!
What a later demand can distinguish.

AuthorityEffect: None.

`c` is a supplied finite code. A decoder has to agree with the demand on
realized codes. The saying "there is simply One" supplies neither the source
nor a family of demands. This file is not a reading of that sentence.
-/

namespace OneLaterDemand

/-- A decoder agrees with the demand on every realized code. -/
def Factors {X C : Type} (c : X → C) (d : X → Bool) : Prop :=
  ∃ δ : C → Bool, ∀ x, δ (c x) = d x

variable {C : Type} [DecidableEq C]

def codeAt {n : Nat} (c : Fin n → C) (seed : C) (i : Nat) : C :=
  if h : i < n then c ⟨i, h⟩ else seed

def demandAt {n : Nat} (d : Fin n → Bool) (i : Nat) : Bool :=
  if h : i < n then d ⟨i, h⟩ else false

/-- Read the source from `k` onward and return the demand at the first realized hit. -/
def scanFrom (c : Nat → C) (d : Nat → Bool) (y : C) (k n : Nat) : Bool :=
  if h : k < n then
    if c k = y then d k else scanFrom c d y (k + 1) n
  else
    false
termination_by n - k

theorem scanFrom_found
    (c : Nat → C) (d : Nat → Bool) (k x n : Nat)
    (hkx : k ≤ x) (hx : x < n)
    (quiet : ∀ i, k ≤ i → i < x → ¬ c i = c x) :
    scanFrom c d (c x) k n = d x := by
  unfold scanFrom
  have hkn : k < n := Nat.lt_of_le_of_lt hkx hx
  simp only [hkn, dite_true]
  by_cases hk : k = x
  · subst hk
    simp
  · have hlt : k < x := Nat.lt_of_le_of_ne hkx hk
    have hne : ¬ c k = c x := quiet k (Nat.le_refl _) hlt
    simp only [hne, ite_false]
    exact scanFrom_found c d (k + 1) x n (Nat.succ_le_of_lt hlt) hx
      (fun i hik hix => quiet i (Nat.le_trans (Nat.le_succ k) hik) hix)
termination_by x - k

def decode {n : Nat} (c : Fin n → C) (d : Fin n → Bool) (y : C) : Bool :=
  scanFrom (codeAt c y) (demandAt d) y 0 n

/-- Every binary demand on `Fin n` factors through `c` exactly when `c` is injective. -/
theorem every_binary_demand_factors_iff_injective
    {n : Nat} (c : Fin n → C) :
    (∀ d : Fin n → Bool, Factors c d) ↔ Function.Injective c := by
  constructor
  · intro allDemands x y same
    let d : Fin n → Bool := fun z => decide (z = x)
    obtain ⟨δ, agrees⟩ := allDemands d
    have left : δ (c x) = true := by simpa [d] using agrees x
    have right : δ (c y) = decide (y = x) := by simpa [d] using agrees y
    have hyx : y = x := by
      have : true = decide (y = x) := by
        rw [← left, ← right]
        exact congrArg δ same
      simpa using this
    exact hyx.symm
  · intro injective d
    refine ⟨decode c d, ?_⟩
    intro x
    have seed : codeAt c (c x) x.val = c x := by simp [codeAt, x.isLt]
    have quiet : ∀ i, 0 ≤ i → i < x.val →
        ¬ codeAt c (c x) i = codeAt c (c x) x.val := by
      intro i _ hix sameCode
      have iLt : i < n := Nat.lt_trans hix x.isLt
      have reduced : c ⟨i, iLt⟩ = c x := by
        simpa [codeAt, iLt, seed] using sameCode
      have eqIndex : (⟨i, iLt⟩ : Fin n) = x := injective reduced
      have : i = x.val := congrArg Fin.val eqIndex
      exact Nat.ne_of_lt hix this
    have found := scanFrom_found (codeAt c (c x)) (demandAt d)
      0 x.val n (Nat.zero_le _) x.isLt quiet
    have read : demandAt d x.val = d x := by simp [demandAt, x.isLt]
    have atCode : scanFrom (codeAt c (c x)) (demandAt d) (c x) 0 n = d x := by
      simpa [seed, read] using found
    simpa [decode] using atCode

end OneLaterDemand

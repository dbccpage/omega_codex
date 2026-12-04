namespace ComputationReview.CutThreshold

def stages : Nat → Nat
  | 0 => 0
  | h+1 => 2 * stages h + (h+1)

theorem stage_count (h : Nat) : stages h + (h+2) = 2 * 2^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [stages, Nat.pow_succ]
    omega

def bitSum (a b c : Bool) := xor (xor a b) c
def carry (a b c : Bool) := (a && b) || (xor a b && c)

theorem full_adder (a b c : Bool) :
    (bitSum a b c).toNat + 2*(carry a b c).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

def value : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * value bs

def addBits : List (Bool × Bool) → Bool → List Bool
  | [], c => [c]
  | (a,b) :: rest, c => bitSum a b c :: addBits rest (carry a b c)

theorem add_value (ab : List (Bool × Bool)) (c : Bool) :
    value (addBits ab c) = value (ab.map Prod.fst) + value (ab.map Prod.snd) + c.toNat := by
  induction ab generalizing c with
  | nil => simp [addBits, value]
  | cons v rest ih =>
    obtain ⟨a,b⟩ := v
    simp only [List.map_cons, addBits, value, ih]
    have step := full_adder a b c
    omega

abbrev Gate := List Bool → Bool

def run : List Gate → List Bool → List Bool
  | [], _ => []
  | g :: gs, s => let b := g s; b :: run gs (b :: s)

def valid : List Gate → List Bool → List Bool → Prop
  | [], _, ys => ys = []
  | _ :: _, _, [] => False
  | g :: gs, s, y :: ys => y = g s ∧ valid gs (y :: s) ys

theorem unique_extension (gs : List Gate) (s ys : List Bool) :
    valid gs s ys ↔ ys = run gs s := by
  induction gs generalizing s ys with
  | nil => rfl
  | cons g gs ih =>
    cases ys with
    | nil => simp [valid, run]
    | cons y ys =>
      simp only [valid, run, List.cons.injEq]
      constructor
      · rintro ⟨rfl, rest⟩
        exact ⟨rfl, (ih _ _).mp rest⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, (ih _ _).mpr rfl⟩

end ComputationReview.CutThreshold

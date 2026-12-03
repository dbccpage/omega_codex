namespace OmegaCodex.Computation.TerminalTrack

/-- The four tape marks of PartrecToTM2. Only the number bits and the list
terminator occur in the main output stack for a singleton result. -/
inductive Mark | bit0 | bit1 | cons | consList deriving DecidableEq
inductive Positive | one | bit0 (tail : Positive) | bit1 (tail : Positive)

def value : Positive → Nat
  | .one => 1
  | .bit0 p => 2 * value p
  | .bit1 p => 2 * value p + 1

def digits : Positive → List Mark
  | .one => [.bit1]
  | .bit0 p => .bit0 :: digits p
  | .bit1 p => .bit1 :: digits p

def number : Option Positive → Nat
  | none => 0
  | some p => value p

def word (p : Option Positive) := (p.map digits).getD [] ++ [.cons]

def decodeStack : List Mark → Option Nat
  | [.cons] => some 0
  | .bit0 :: tail => (decodeStack tail).map (fun n => 2*n)
  | .bit1 :: tail => (decodeStack tail).map (fun n => 2*n+1)
  | _ => none

private theorem digits_right (p : Positive) :
    decodeStack (digits p ++ [.cons]) = some (value p) := by
  induction p with
  | one => rfl
  | bit0 p ih => change Option.map (fun n => 2*n) (decodeStack (digits p ++ [.cons])) = _; rw [ih]; rfl
  | bit1 p ih => change Option.map (fun n => 2*n+1) (decodeStack (digits p ++ [.cons])) = _; rw [ih]; rfl

def markedPrefix : List (Option Mark) → List Mark
  | some a :: rest => a :: markedPrefix rest
  | _ => []

def decode (track : List (Option Mark)) : Option Nat := decodeStack (markedPrefix track).reverse

private theorem markedPrefix_padding (xs : List Mark) (k : Nat) :
    markedPrefix (xs.map some ++ List.replicate k none) = xs := by
  induction xs with
  | nil => cases k <;> rfl
  | cons x xs ih => simp [markedPrefix,ih]

/-- Any finite representative of the compiler's blank-padded, reversed main
track yields the same value, including zero and any number of trailing blanks. -/
theorem decode_terminal (p : Option Positive) (k : Nat) :
    decode (((word p).reverse.map some) ++ List.replicate k none) = some (number p) := by
  unfold decode; rw [markedPrefix_padding,List.reverse_reverse]
  cases p with
  | none => rfl
  | some p => exact digits_right p

/-- Every natural has a source positive-binary encoding, with zero encoded by the empty word. -/
theorem encodable (n : Nat) : ∃ p, number p=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact ⟨none,rfl⟩
    | 1 => exact ⟨some .one,rfl⟩
    | k+2 =>
      obtain ⟨p,hp⟩ := ih ((k+2)/2) (by omega)
      cases p with
      | none => change 0=(k+2)/2 at hp; exact False.elim (by omega)
      | some p =>
        change value p=(k+2)/2 at hp
        by_cases h : (k+2)%2=0
        · exact ⟨some (.bit0 p),by change 2*value p=k+2; omega⟩
        · exact ⟨some (.bit1 p),by change 2*value p+1=k+2; omega⟩

end OmegaCodex.Computation.TerminalTrack

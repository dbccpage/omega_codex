import Std

/- Supplied engineering semantics for the selected flat AutoP core. -/
namespace AutoPFinite

inductive Scalar where
  | bool | nat | bits | mask | id (name : String) | enum (name : String) (members : List String)
  deriving DecidableEq, Repr

def Scalar.bound : Scalar → Nat
  | .bool => 2
  | .nat | .id _ => 2^64
  | .bits => 16
  | .mask => 32
  | .enum _ ms => ms.length

abbrev Cell (s : Scalar) := Fin s.bound
abbrev Heading := List (String × Scalar)

structure RowType where
  entity : Option String := none
  fields : Heading
  deriving DecidableEq, Repr

inductive Cells : Heading → Type where
  | nil : Cells []
  | cons {name : String} {s : Scalar} {fs : Heading} (head : Cell s) (tail : Cells fs) :
      Cells ((name, s) :: fs)
  deriving DecidableEq

def Cells.data : Cells fs → List Nat
  | .nil => []
  | .cons x xs => x.val :: xs.data

def Cells.read (fs : Heading) (ns : List Nat) : Option (Cells fs) :=
  match fs, ns with
  | [], [] => some .nil
  | (_, s) :: fs, n :: ns =>
    if h : n < s.bound then (.cons ⟨n, h⟩) <$> Cells.read fs ns else none
  | _, _ => none

def CellsValid : Heading → List Nat → Prop
  | [], [] => True
  | (_, s) :: fs, n :: ns => n < s.bound ∧ CellsValid fs ns
  | _, _ => False

theorem cells_valid (xs : Cells fs) : CellsValid fs xs.data := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨x.isLt, ih⟩

theorem cells_read_data (xs : Cells fs) : Cells.read fs xs.data = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Cells.read, Cells.data, x.isLt, ih]

theorem cells_data_injective {xs ys : Cells fs} (h : xs.data = ys.data) : xs = ys := by
  have := congrArg (Cells.read fs) h
  simpa [cells_read_data] using this

inductive Column : Heading → Nat → Scalar → Type where
  | here : Column ((name, s) :: fs) 0 s
  | next : Column fs i s → Column (f :: fs) (i+1) s

def Column.get : Column fs i s → Cells fs → Cell s
  | .here, .cons x _ => x
  | .next p, .cons _ xs => p.get xs

def column (fs : Heading) (i : Nat) : Option (Σ s, Column fs i s) :=
  match fs, i with
  | [], _ => none
  | (_, s) :: _, 0 => some ⟨s, .here⟩
  | _ :: fs, i+1 => do
    let ⟨s, p⟩ ← column fs i
    pure ⟨s, .next p⟩

inductive Ty where
  | scalar (s : Scalar)
  | row (r : RowType)
  | rel (r : RowType)
  | option (r : RowType)
  deriving DecidableEq, Repr

abbrev Val : Ty → Type
  | .scalar s => Cell s
  | .row r => Cells r.fields
  | .rel r => List (Cells r.fields)
  | .option r => Option (Cells r.fields)

instance (t : Ty) : DecidableEq (Val t) := by cases t <;> unfold Val <;> infer_instance

inductive Data where
  | scalar (n : Nat)
  | row (ns : List Nat)
  | rel (rows : List (List Nat))
  | option (row : Option (List Nat))
  deriving DecidableEq, Repr

def eraseVal : (t : Ty) → Val t → Data
  | .scalar _, n => .scalar n.val
  | .row _, xs => .row xs.data
  | .rel _, rs => .rel (rs.map Cells.data)
  | .option _, r => .option (r.map Cells.data)

def ValueTyped : Ty → Data → Prop
  | .scalar s, .scalar n => n < s.bound
  | .row r, .row ns => CellsValid r.fields ns
  | .rel r, .rel rs => ∀ ns ∈ rs, CellsValid r.fields ns
  | .option r, .option (some ns) => CellsValid r.fields ns
  | .option _, .option none => True
  | _, _ => False

theorem erase_value_typed (t : Ty) (v : Val t) : ValueTyped t (eraseVal t v) := by
  cases t with
  | scalar s => exact v.isLt
  | row r => exact cells_valid v
  | rel r =>
    intro ns h
    obtain ⟨xs, _, rfl⟩ := List.mem_map.mp h
    exact cells_valid xs
  | option r => cases v with
    | none => trivial
    | some xs => exact cells_valid xs

inductive Env : List Ty → Type where
  | nil : Env []
  | cons : Val t → Env ts → Env (t :: ts)

inductive Slot : List Ty → Nat → Ty → Type where
  | here : Slot (t :: ts) 0 t
  | next : Slot ts i t → Slot (u :: ts) (i+1) t

def Slot.get : Slot ts i t → Env ts → Val t
  | .here, .cons x _ => x
  | .next p, .cons _ xs => p.get xs

def slot (ts : List Ty) (i : Nat) : Option (Σ t, Slot ts i t) :=
  match ts, i with
  | [], _ => none
  | t :: _, 0 => some ⟨t, .here⟩
  | _ :: ts, i+1 => do
    let ⟨t, p⟩ ← slot ts i
    pure ⟨t, .next p⟩

inductive Fault where
  | refused | stopped
  deriving DecidableEq, Repr

abbrev Result := Except Fault

def checkedNat (n : Nat) : Result (Cell .nat) :=
  if h : n < 2^64 then .ok ⟨n, h⟩ else .error .stopped

theorem checked_nat_success {n : Nat} {v : Cell .nat}
    (h : checkedNat n = .ok v) : v.val = n ∧ n < 2^64 := by
  unfold checkedNat at h
  split at h
  next hn => cases h; exact ⟨rfl, hn⟩
  next => cases h

def boolCell (b : Bool) : Cell .bool := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
def cellBool (b : Cell .bool) : Bool := b.val == 1

theorem bool_cell_roundtrip (b : Bool) : cellBool (boolCell b) = b := by
  cases b <;> rfl

end AutoPFinite

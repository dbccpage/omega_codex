import Std.Data.HashMap
namespace OneAleph.Finite

def cells (n : Nat) := (List.range (n+1)).flatMap fun b =>
  (List.range (b+1)).reverse.map fun a => (a,b)

def extensions (n : Nat) (marked : Bool) : Nat := Id.run do
  let q := (cells n).filter fun i => i.1 > 0
  let pred := q.zipIdx.map fun (y,k) =>
    (2^k, q.zipIdx.foldl (fun s (x,j) =>
      if x != y && y.1 ≤ x.1 && x.2 ≤ y.2 then s + 2^j else s) (0 : Nat))
  let mut layer : Std.HashMap Nat Nat := (∅ : Std.HashMap Nat Nat).insert (if marked then 1 else 0) 1
  for _ in [:q.length - (if marked then 1 else 0)] do
    let mut next : Std.HashMap Nat Nat := ∅
    for (mask,v) in layer do
      for (bit,need) in pred do
        if mask &&& bit == 0 && mask &&& need == need then
          let m := mask + bit
          next := next.insert m (next.getD m 0 + v)
    layer := next
  return layer.getD (2^q.length-1) 0

def atCell (n : Nat) (t : Array Nat) (a b : Nat) := t[a*(n+1)+b]!

def ek (n : Nat) (t : Array Nat) : Bool := Id.run do
  let l := atCell n t
  for x in [:n+1] do
    for u in [:n+1] do
      for v in [u:n+1] do
        if l u v > l (l x u) (l x v) then return false
  return true

inductive Mode where | all | closed | unit | both | upper | base
  deriving BEq

def count (n : Nat) (mode : Mode) : List (Nat × Nat) → Array Nat → Nat
  | [],t => if mode == .all || mode == .unit || mode == .base || ek n t then 1 else 0
  | (a,b)::rest,t =>
    let l := atCell n t
    let lo := if a == b then 1 else max (l (a+1) b) (l a (b-1))
    let hi := if mode == .base then max 1 b else n
    (List.range (hi+1-lo)).foldl (fun s i =>
      let v := lo+i
      if (a == 1 && mode != .all && mode != .closed && v != b) ||
          (a == 0 && mode == .upper && v != n) then s
      else s + count n mode rest (t.set! (a*(n+1)+b) v)) 0

def tables (n : Nat) (m : Mode) := count n m (cells n) (Array.replicate ((n+1)^2) 0)

def partitions (n : Nat) : Nat := Id.run do
  let mut good := 0
  for mask in [:2^(n*(n-1)/2)] do
    let edge := fun (i j : Nat) =>
      let b := max i j
      i != j && mask.testBit (b*(b-1)/2 + min i j)
    let xs := List.range n
    if xs.all fun i => xs.all fun j => edge i j || xs.all fun k => edge i k == edge j k then
      good := good+1
  return good

def check (s : String) (got expected : List Nat) : IO Unit := do
  unless got == expected do throw (IO.userError s!"{s}: {got} ≠ {expected}")
  IO.println s!"{s}: {got}"

def replay : IO Unit := do
  let ns := fun n => (List.range n).map Nat.succ
  let seq := fun n m => (ns n).map fun i => tables i m
  check "all" (seq 3 .all) [1,14,594]
  check "EK" (seq 3 .closed) [1,4,20]
  check "unit" (seq 3 .unit) [1,6,99]
  check "unit EK" (seq 4 .both) [1,2,3,11]
  check "upper" (seq 5 .upper) [1,1,2,9,76]
  check "base unit" (seq 5 .base) [1,2,11,170,7429]
  check "partitions" ((ns 6).map partitions) [1,2,5,15,52,203]
  check "extensions" ((ns 8).map (extensions · false))
    [1,2,16,768,292864,1100742656,48608795688960,29258366996258488320]
  check "K-first" ((ns 8).map (extensions · true))
    [1,1,5,168,48048,141892608,5091106775040,2553678271768166400]

#eval replay
end OneAleph.Finite

import WitnessedDifference.OmegaOneHandoff

/-! Independent finite replay. The observed path is reconstructed as its start,
end, and crossing count on the single agreed edge. Each next name is predicted
from the preceding name. The Python checker instead compares vertex sequences.
Print one line per sheet pair, with e/d/r for equal/different/refused. -/
namespace OmegaOnePathReplay

open WitnessedDifference.OmegaOneHandoff (Sheet accepts)

structure Reading where
  start : Nat
  finish : Nat
  crossings : Nat

def scan (p : Nat × Nat) (current count : Nat) : List Nat → Option (Nat × Nat)
  | [] => some (current, count)
  | x :: xs =>
    let expected := if current = p.1 then p.2 else p.1
    if x = expected then scan p x (count + 1) xs else none

def read (p : Nat × Nat) : List Nat → Option Reading
  | [] => none
  | x :: xs => do
    guard (x = p.1 ∨ x = p.2)
    let (last, count) ← scan p x 0 xs
    pure ⟨x, last, count⟩

def verdict (l r : Sheet) (history : Bool) (xs ys : List Nat) : Char := Id.run do
  unless accepts .edge l r do return 'r'
  let some p := l.edge | return 'r'
  let some a := read p xs | return 'r'
  let some b := read p ys | return 'r'
  if a.start != b.start || a.finish != b.finish then return 'r'
  if history && a.crossings != b.crossings then return 'd'
  return 'e'

def words : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => [3, 8, 13].flatMap fun x => (words n).map (x :: ·)

def sheet (scope : Nat) (edge : Option (Nat × Nat)) : Sheet := ⟨scope, [60, 62], edge, none⟩

def panels : List (Sheet × Sheet) :=
  let a := sheet 7 (some (3, 8))
  let b := sheet 7 (some (8, 3))
  [(a, b), (b, a), (a, sheet 7 (some (3, 13))), (a, sheet 8 (some (8, 3))),
   (a, sheet 7 none)]

def alternating (start count : Nat) : List Nat :=
  (List.range (count + 1)).map fun i =>
    if i % 2 == 0 then start else if start == 3 then 8 else 3

def render : IO Unit := do
  let cases := (List.range 5).flatMap words
  for (l, r) in panels do
    let mut row := ""
    for hist in [false, true] do
      for xs in cases do
        for ys in cases do
          row := row.push (verdict l r hist xs ys)
    IO.println row
  let mut parallel := ""
  for (l, r) in panels.take 2 do
    for hist in [false, true] do
      for start in [3, 8] do
        for i in List.range 33 do
          for j in List.range 33 do
            if i % 2 == j % 2 then
              parallel := parallel.push (verdict l r hist (alternating start i) (alternating start j))
  IO.println parallel

end OmegaOnePathReplay

def main : IO Unit := OmegaOnePathReplay.render

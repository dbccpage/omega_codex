/-
# OBL-04 evaluator: the proved model over the declared family F

AuthorityEffect: None. This program evaluates the executable model of
`PricedObservation` (omega_codex lean4/PricedObservation.lean, pinned copy beside this file)
on every member of a declared finite family and prints one line per instance. It decides
nothing: `obl04_correspondence` (omega_wdp) enumerates the same family in Rust, runs the Rust
solver and verifier, and compares. Evaluating the model trusts the Lean compiler as well as
the kernel.

The values printed are the model's own definitions, which the module's theorems tie to the
specification: `fixedOpt` (`fixedOpt_spec`), `cost` and `sufficientB` per suite
(`sufficientB_iff`, `fixedTable_complete`), `V` and `pick` per subset (T3 to T5,
`bellmanTable_complete`, `pick_spec`), `adaptiveOpt` (T6), and the bad pairs through
`separators` (T2, `badPair_iff_separators_nil`).

## Families (fixed by OBL-04)

* `F`: `n ≤ 3` states, `k ≤ 3` instruments, binary outcomes, prices in `{1, 2, 3}`, `den = 1`.
  The report and the question range over all equality patterns on the states (restricted
  growth strings), since both sides use only equality of labels (A4). Every instrument
  ranges over all `2^n` binary outcome rows. Count: 368464.
* `H`: the same with `n ≤ 2` and `den = 2` (rational prices `1/2, 1, 3/2`), which exercises
  the scaling relation of T0. Count: 7839.
* Named witnesses from `Witness`: `fourState` and `submittedInfeasible` (full tables) and
  `fano` (fixed table only; its 256-row Bellman table is not evaluated here).

## Line format

`fam;n;k;den;p;q;m;c;fixedOpt;ftab;adaptiveOpt;btab;bad` where `p`, `q` and `c` are
comma-separated, `m` lists each instrument's outcome row as dot-separated values, separated
by `/`; `ftab` is `cost:bit` for every instrument mask `0 .. 2^k - 1` (bit `i` of the mask is
instrument `i`); `btab` is `V:pick` for every state mask `0 .. 2^n - 1` (`-` for no action),
or `*` when not evaluated; `bad` lists the bad pairs `x-y` with `x < y`. Costs are natural
numerators over `den`; `inf` is infeasible.
-/
import PricedObservation

open OmegaCodex.PricedObservation

namespace Obl04

def costText : Cost → String
  | .fin v => toString v
  | .inf => "inf"

def bitSet (mask i : Nat) : Bool := (mask >>> i) % 2 == 1

def joinWith (sep : String) (l : List String) : String := sep.intercalate l

/-- One evaluated line for an instance whose labels are natural numbers. -/
def line {n k : Nat} (fam : String) (inst : Instance n k Nat Nat Nat) (bellman : Bool) : String :=
  let st := states n
  let sh := shelf k
  let p := joinWith "," (st.map fun x => toString (inst.report x))
  let q := joinWith "," (st.map fun x => toString (inst.question x))
  let m := joinWith "/" (sh.map fun i => joinWith "." (st.map fun x => toString (inst.meas i x)))
  let c := joinWith "," (sh.map fun i => toString (inst.price i))
  let ftab := joinWith "," ((List.range (2 ^ k)).map fun mask =>
    let S := sh.filter fun i => bitSet mask i.val
    toString (cost inst S) ++ ":" ++ (if sufficientB inst S then "1" else "0"))
  let btab :=
    if bellman then
      joinWith "," ((List.range (2 ^ n)).map fun mask =>
        let C := st.filter fun x => bitSet mask x.val
        costText (V inst C) ++ ":" ++
          (match pick inst C with
           | some i => toString i.val
           | none => "-"))
    else "*"
  let adaptive := if bellman then costText (adaptiveOpt inst) else "*"
  let bad := joinWith "," (st.flatMap fun x => (st.filter fun y => decide (x.val < y.val)).filterMap fun y =>
    if inst.report x = inst.report y ∧ inst.question x ≠ inst.question y ∧ separators inst x y = []
    then some (toString x.val ++ "-" ++ toString y.val) else none)
  joinWith ";" [fam, toString n, toString k, toString inst.den, p, q, m, c,
    costText (fixedOpt inst), ftab, adaptive, btab, bad]

/-- Restricted growth strings of length `n`, in lexicographic order. -/
def rgs : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (rgs n).flatMap fun s =>
      let top := if s.isEmpty then 1 else s.foldl Nat.max 0 + 2
      (List.range top).map fun v => s ++ [v]

/-- All `k`-tuples over `vals`, lexicographic with the first entry most significant. -/
def tuples (vals : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => vals.flatMap fun v => (tuples vals k).map fun t => v :: t

def mk (n k den : Nat) (p q : List Nat) (rows : List Nat) (c : List Nat) :
    Instance n k Nat Nat Nat where
  report := fun x => p.getD x.val 0
  question := fun x => q.getD x.val 0
  meas := fun i x => if bitSet (rows.getD i.val 0) x.val then 1 else 0
  price := fun i => c.getD i.val 0
  den := den

def family (h : IO.FS.Handle) (fam : String) (maxN den : Nat) : IO Nat := do
  let mut count := 0
  for n in List.range (maxN + 1) do
    for k in List.range 4 do
      for p in rgs n do
        for q in rgs n do
          for rows in tuples (List.range (2 ^ n)) k do
            for c in tuples [1, 2, 3] k do
              h.putStrLn (line fam (mk n k den p q rows c) true)
              count := count + 1
  return count

end Obl04

open Obl04 in
def main (args : List String) : IO UInt32 := do
  match args with
  | [out] =>
    IO.FS.withFile out .write fun h => do
      let f ← family h "F" 3 1
      let hh ← family h "H" 2 2
      h.putStrLn (line "W.fourState" Witness.fourState true)
      h.putStrLn (line "W.submittedInfeasible" Witness.submittedInfeasible true)
      h.putStrLn (line "W.fano" Witness.fano false)
      IO.println s!"obl04_eval: F {f} H {hh} witnesses 3"
    return 0
  | _ =>
    IO.eprintln "usage: obl04_eval <out>"
    return 2

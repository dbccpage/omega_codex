/-!
# Host fixtures

An independent executable statement of the host's arithmetic, over integers.
It prints the expected values that the Rust engine and the Python boundary are
tested against. It proves nothing about the Rust code.

Regenerate: `lean --run lean/HostFixtures.lean > code/tests/fixtures/host_cases.jsonl`
-/

structure Edge where
  u : Nat
  v : Nat
  w : Int
  c : Int

def residual (x : List Int) (e : Edge) : Int := e.c - (x.getD e.v 0 - x.getD e.u 0)

def defect (es : List Edge) (x : List Int) : Int :=
  (es.map fun e => e.w * (residual x e).natAbs).foldl (· + ·) 0

def divergence (es : List Edge) (z : List Int) (k : Nat) : Int :=
  ((es.zip z).map fun (e, q) => (if e.v = k then q else 0) - (if e.u = k then q else 0)).foldl (· + ·) 0

def pairing (es : List Edge) (x z : List Int) : Int :=
  ((es.zip z).map fun (e, q) => q * residual x e).foldl (· + ·) 0

/-- The host's verdict on a dual witness, in the host's order of checks. -/
def dualVerdict (n : Nat) (es : List Edge) (x z : List Int) : String :=
  if (List.range n).any (fun k => divergence es z k != 0) then "DUAL_NOT_CIRCULATION"
  else if (es.zip z).any (fun (e, q) => Int.ofNat q.natAbs > e.w) then "DUAL_EXCEEDS_WEIGHT"
  else if pairing es x z != defect es x then "DUALITY_GAP"
  else "OK"

/-- All directed edges on `n` vertices that the case seed switches on. -/
def pick (seed : Nat) : Nat × List Edge × List Int × List Int :=
  let r (i m : Nat) : Nat := ((seed * 7919 + i * 104729 + 13) * 48271 % 2147483647) / 97 % m
  let n := 3
  let pairs := [(0, 1), (1, 2), (2, 0), (0, 2)]
  let es := (List.range 4).filterMap fun i =>
    if i < 3 || r i 2 = 0 then
      let (u, v) := pairs.getD i (0, 1)
      some { u := u, v := v, w := Int.ofNat (1 + r (i + 10) 3), c := Int.ofNat (r (i + 20) 9) - 4 }
    else none
  let x := (List.range n).map fun i => Int.ofNat (r (i + 30) 7) - 3
  -- Every third case is the unit circulation on the triangle, so passing duals occur.
  let q : Int := Int.ofNat (r 40 3) - 1
  let z := if seed % 3 = 0 then es.map (fun e => if e.u = 0 && e.v = 2 then 0 else q)
           else es.zipIdx.map fun (_, i) => Int.ofNat (r (i + 50) 5) - 2
  (n, es, x, z)

def ints (l : List Int) : String := "[" ++ ",".intercalate (l.map fun i => s!"\"{i}\"") ++ "]"

def line (seed : Nat) : String :=
  let (n, es, x, z) := pick seed
  let names := ["a", "b", "c"]
  let edges := ",".intercalate (es.map fun e =>
    "{\"u\":\"" ++ names.getD e.u "?" ++ "\",\"v\":\"" ++ names.getD e.v "?" ++ s!"\",\"weight\":\"{e.w}\"}")
  "{\"case\":" ++ toString seed ++
  ",\"problem\":{\"schema\":\"sg.problem/v1\",\"problem_id\":\"case" ++ toString seed ++
  "\",\"vertices\":[\"a\",\"b\",\"c\"],\"edges\":[" ++ edges ++ "],\"claims\":" ++ ints (es.map (·.c)) ++ "}" ++
  ",\"section\":" ++ ints x ++ ",\"dual\":" ++ ints z ++
  s!",\"defect\":\"{defect es x}\",\"initial_defect\":\"{defect es (List.replicate n 0)}\"" ++
  ",\"dual_verdict\":\"" ++ dualVerdict n es x z ++ "\"}"

/-- Cases where the duals are exactly optimal, found by search over a small box. -/
def box : List (List Int) :=
  let r := [-4, -3, -2, -1, 0, 1, 2, 3, 4]
  r.flatMap fun b => r.map fun c => [0, b, c]

def optimalLine (seed : Nat) : Option String := do
  let (n, es, _, _) := pick seed
  let x ← box.find? fun x => box.all fun y => defect es x ≤ defect es y
  let zs := [-3, -2, -1, 0, 1, 2, 3]
  let all := es.foldr (fun _ acc => zs.flatMap fun q => acc.map (q :: ·)) [[]]
  let z ← all.find? fun z => dualVerdict n es x z == "OK"
  let names := ["a", "b", "c"]
  let edges := ",".intercalate (es.map fun e =>
    "{\"u\":\"" ++ names.getD e.u "?" ++ "\",\"v\":\"" ++ names.getD e.v "?" ++ s!"\",\"weight\":\"{e.w}\"}")
  pure ("{\"case\":" ++ toString (1000 + seed) ++
    ",\"problem\":{\"schema\":\"sg.problem/v1\",\"problem_id\":\"opt" ++ toString seed ++
    "\",\"vertices\":[\"a\",\"b\",\"c\"],\"edges\":[" ++ edges ++ "],\"claims\":" ++ ints (es.map (·.c)) ++ "}" ++
    ",\"section\":" ++ ints x ++ ",\"dual\":" ++ ints z ++
    s!",\"defect\":\"{defect es x}\",\"initial_defect\":\"{defect es (List.replicate n 0)}\"" ++
    ",\"dual_verdict\":\"OK\"}")

def main : IO Unit := do
  for seed in List.range 120 do IO.println (line seed)
  for seed in List.range 40 do
    match optimalLine seed with
    | some l => IO.println l
    | none => pure ()

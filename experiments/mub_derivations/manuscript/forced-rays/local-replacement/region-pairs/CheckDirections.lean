import Std

/- Standalone integer replay. Input records contain four membership bits followed by
   ten little-endian uint16 phase endpoints on the 512-tick circle. -/
namespace CheckDirections

abbrev Interval := Int × Int
abbrev Label := Array Interval × Nat
def scale : Nat := 2^32

def atanPartial (q count : Nat) : Rat := Id.run do
  let mut s : Rat := 0
  for k in [0:count] do
    let t := 1 / (((2*k+1) * q^(2*k+1) : Nat) : Rat)
    s := if k % 2 == 0 then s+t else s-t
  return s

def piLo : Rat := 3141592653/1000000000
def piHi : Rat := 3141592654/1000000000

def cosPartial (x : Rat) (count : Nat) : Rat := Id.run do
  let mut term : Rat := 1
  let mut s : Rat := 1
  for k in [1:count+1] do
    term := -term*x*x / (((2*k-1)*(2*k) : Nat) : Rat)
    s := s + term
  return s

def root (k : Nat) : Interval := Id.run do
  let m := min k (512-k)
  let a := min m (256-m)
  if a == 128 then return (0, 0)
  let x := (a : Rat) / 256
  let lo := (cosPartial (piHi*x) 11 * scale).floor
  let hi := (cosPartial (piLo*x) 10 * scale).ceil
  return if m ≤ 128 then (lo,hi) else (-hi,-lo)

def cosRange (table : Array Interval) (a b : Int) : Interval := Id.run do
  let l := table[(a%512).toNat]!
  let h := table[(b%512).toNat]!
  let lower := if a+(256-a)%512 ≤ b then -(scale : Int) else min l.1 h.1
  let upper := if a+(-a)%512 ≤ b then (scale : Int) else max l.2 h.2
  return (lower, upper)

def projections (table : Array Interval) (u v : Label) : Nat × Nat := Id.run do
  let mut lo : Int := 0
  let mut hi : Int := 0
  for k in [0:32] do
    let theta : Int := 8 + 16*(k : Int)
    let mut bot : Int := 0
    let mut top : Int := 0
    for j in [0:6] do
      let a := u.1[j]!
      let b := v.1[j]!
      let p := cosRange table (b.1-a.2-theta) (b.2-a.1-theta)
      bot := bot + p.1
      top := top + p.2
    lo := max lo bot
    hi := max hi top
  return (lo.toNat, hi.toNat)

def inProduct (a b : Nat) := (a.testBit 0 && b.testBit 1) || (a.testBit 2 && b.testBit 3)

def cliqueTypes (adj bits : Array Nat) (need : Nat) (cands : List Nat) (hits : Nat) : List Nat :=
  match need with
  | 0 => [hits]
  | k+1 => cands.flatMap fun i =>
      cliqueTypes adj bits k (cands.filter (fun j => i < j && adj[i]!.testBit j)) (hits ||| bits[i]!)

def readLabels (bytes : ByteArray) : Except String (Array Label) := do
  unless bytes.size > 0 && bytes.size%21 == 0 do throw "invalid label stream"
  let mut labels := #[]
  for i in [0:bytes.size/21] do
    let p := 21*i
    let bits := (bytes.get! p).toNat
    unless bits < 16 do throw "invalid region bits"
    let mut phase := #[(0,0)]
    for j in [0:5] do
      let k := p+1+4*j
      let read16 := fun x => (bytes.get! x).toNat + 256*(bytes.get! (x+1)).toNat
      let a := read16 k
      let b := read16 (k+2)
      unless a ≤ b && b ≤ 512 do throw "invalid label endpoints"
      phase := phase.push ((a : Int), (b : Int))
    labels := labels.push (phase,bits)
  return labels

def check (raw : ByteArray) (q : Nat) : Except String (Nat × Nat × Nat × Nat × Nat) := do
  unless q > 6 do throw "invalid gap"
  -- Alternating arctangent sums and π = 16 atan(1/5) − 4 atan(1/239).
  unless piLo < 16 * atanPartial 5 10 - 4 * atanPartial 239 5 &&
      16 * atanPartial 5 11 - 4 * atanPartial 239 4 < piHi do throw "pi bracket"
  let labels ← readLabels raw
  let n := labels.size
  let table := (List.range 512).toArray.map root
  let c := table[8]!.1.toNat
  unless c > 0 do throw "invalid direction aperture"
  let mut adj := Array.replicate n 0
  let mut edges := 0
  for i in [0:n] do
    for j in [i:n] do
      let a := labels[i]!
      let b := labels[j]!
      let (lo,hi) := projections table a b
      if lo == 0 then
        if i == j then throw "unresolved self-orthogonality"
        adj := adj.set! i (adj[i]! ||| (1 <<< j))
        adj := adj.set! j (adj[j]! ||| (1 <<< i))
        edges := edges+1
      if inProduct a.2 b.2 || inProduct b.2 a.2 then
        unless q*lo^2 > (6*q+36)*scale^2 || q*hi^2 < (6*q-36)*c^2 do
          throw "region gap unresolved"
  let types := cliqueTypes adj (labels.map (·.2)) 6 (List.range n) 0
  unless types.all (fun t => t == 3 || t == 14 || t == 13) do throw "unsupported clique type"
  return (edges,types.length,types.count 3,types.count 14,types.count 13)

end CheckDirections

def main (args : List String) : IO UInt32 := do
  let [file, gap] := args | throw (IO.userError "expected label file and reciprocal gap denominator")
  let some q := gap.toNat? | throw (IO.userError "invalid gap denominator")
  match CheckDirections.check (← IO.FS.readBinFile file) q with
  | .ok (edges, n, a, b, c) => IO.println s!"{edges} {n} {a} {b} {c}"; return 0
  | .error why => IO.eprintln why; return 1

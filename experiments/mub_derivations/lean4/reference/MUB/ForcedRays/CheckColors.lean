import Std

/- Independent executable audit of raw bin bytes, owners and colors. -/
namespace CheckColors

def scale : Nat := 100000000
def center : Array Int := #[128,14,0,126,114]
def half : Array Nat := #[15,16,29,13,11]

def loCos (k : Nat) : Int := Id.run do
  let j := min k (192-k)
  if j == 96 then return -(scale : Int)
  let t : Rat := (710*j : Nat) / (113*192 : Rat)
  let mut term : Rat := 1
  let mut acc : Rat := term
  for i in [1:12] do
    term := -(term*t*t) / ((2*i-1)*(2*i) : Nat)
    acc := acc + term
  return (acc * (scale : Rat)).floor

def roots : Array Int := (List.range 192).toArray.map loCos

def sqrtUp (n : Nat) : Nat :=
  let r := n.sqrt
  if r*r == n then r else r+1

def wrap (v : Int) : Int := (v+96)%192-96

structure Ball where
  center : Array Int
  q : Nat
  color : Nat
deriving Inhabited

structure TestBall where
  phases : Array Nat
  rad : Nat
deriving Inhabited

def phases (c : Array Int) : Array Nat := Id.run do
  let v := #[0] ++ c
  let mut a := #[]
  for i in [0:6] do
    for j in [0:i] do a := a.push (((v[i]! - v[j]!) % 192).toNat)
  return a

def bound (c : Array Int) (v : Array Int) : Nat := Id.run do
  let mut squares : Int := 0
  let mut total : Int := 0
  for j in [0:5] do
    let z := wrap (c[j]! - v[j]!)
    squares := squares + z*z
    total := total + z
  return (6*squares-total*total).toNat

def safePair (tbl : Array Int) (a b : TestBall) : Bool := Id.run do
  let mut s : Int := 6*scale
  for j in [0:15] do
    let n := (a.phases[j]! + 192 - b.phases[j]!) % 192
    s := s + 2*tbl[n]!
  let rhs : Nat := scale * (710*(a.rad+b.rad))^2
  return s * (((113*192*scale : Nat)^2 : Nat) : Int) > (rhs : Int)

def check (bins owners colors : ByteArray) : Except String (Nat × Nat × Nat) := do
  unless bins.size > 0 && bins.size % 5 == 0 && owners.size % 2 == 0 &&
      colors.size > 0 && colors.size ≤ 65535 do throw "invalid input lengths"
  let mut labels : Array (Option Ball) := Array.replicate colors.size none
  let mut seen : Std.HashSet Nat := Std.HashSet.emptyWithCapacity (bins.size / 5)
  let mut consumed := 0
  let mut insideCount := 0
  for i in [0:bins.size/5] do
    let mut v := #[]
    let mut key := 0
    let mut inside := true
    for j in [0:5] do
      let k := (bins.get! (5*i+j)).toNat
      unless k < 192 && k % 2 == 1 do throw "invalid midpoint"
      key := 192 * key + k
      v := v.push (k : Int)
      if (wrap ((k : Int)-center[j]!)).natAbs + 1 > half[j]! then inside := false
    if seen.contains key then throw "repeated bin"
    seen := seen.insert key
    if inside then
      insideCount := insideCount+1
    else
      unless consumed+2 ≤ owners.size do throw "missing owner"
      let id := (owners.get! consumed).toNat + 256*(owners.get! (consumed+1)).toNat
      consumed := consumed+2
      unless id < colors.size do throw "owner outside palette"
      let color := (colors.get! id).toNat
      unless color < 5 do throw "invalid color"
      match labels[id]! with
      | none => labels := labels.set! id (some ⟨v,0,color⟩)
      | some b => labels := labels.set! id (some {b with q := max b.q (bound b.center v)})
  unless consumed == owners.size do throw "surplus owner"
  let mut groups : Array (Array TestBall) := Array.replicate 5 #[]
  let binRad := sqrtUp (29*scale^2)
  for x in labels do
    let some b := x | throw "unused label"
    let t := TestBall.mk (phases b.center) (sqrtUp (b.q*scale^2)+binRad)
    groups := groups.set! b.color ((groups[b.color]!).push t)
  let tbl := roots
  let mut count := 0
  for group in groups do
    for i in [0:group.size] do
      for j in [0:i+1] do
        unless safePair tbl group[i]! group[j]! do throw "same-color overlap unresolved"
        count := count+1
  return (bins.size/5,insideCount,count)

end CheckColors

def main (args : List String) : IO UInt32 := do
  let [bins,owners,colors] := args | throw (IO.userError "expected raw bins, owners and colors")
  match CheckColors.check (← IO.FS.readBinFile bins) (← IO.FS.readBinFile owners)
      (← IO.FS.readBinFile colors) with
  | .error why => IO.eprintln why; return 1
  | .ok (n,k,p) => IO.println s!"{n} {k} {p}"; return 0

import WitnessedDifference.ConstructiveRationalHost
open WitnessedDifference FiniteHermitianization ConstructiveRationalHost
set_option warn.classDefReducibility false
instance : Inhabited Q := ⟨0⟩
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
  Lean.Grind.Semiring.nsmul Lean.Grind.Ring.zsmul
  Lean.Grind.Semiring.npow Lean.Grind.Field.zpow

def require (b : Bool) (label : String) : IO Unit :=
  if b then pure () else throw (IO.userError ("rational-host: " ++ label))
def raw (n d : Int) : IO Q :=
  if hd : 0 < d then pure (Q.mk ⟨n,d,hd⟩)
  else throw (IO.userError "rational-host: positive raw denominator")
def fraction (s : String) : IO Q := do
  let (ns,ds) ← match s.splitOn "/" with
    | [n,d] => pure (n,d)
    | _ => throw (IO.userError "rational-host: fraction fields")
  let n ← match ns.toInt? with
    | some n => pure n
    | none => throw (IO.userError "rational-host: numerator")
  let d ← match ds.toNat? with
    | some d => pure d
    | none => throw (IO.userError "rational-host: denominator")
  require (d > 0 && n.natAbs.gcd d == 1 && s == s!"{n}/{d}") "canonical fraction"
  raw n (Int.ofNat d)
def fields (row : String) (headers : List String) (extra : Nat) : IO (Array String) := do
  let t := (row.splitOn " ").toArray
  require (t.size == headers.length+extra) "field count"
  for i in List.range headers.length do
    require (t[i]! == headers[i]!) "row identity/order"
  pure t
def values (t : Array String) (start : Nat) (qs : List Q) : IO Unit := do
  for i in List.range qs.length do
    let expected ← fraction t[start+i]!
    require (qs[i]! == expected) "arithmetic values"
def bit (b : Bool) : String := if b then "1" else "0"
def leHost (a b : Q) : Bool := @decide (a ≤ b) (ConstructiveRationalHost.decidableLE a b)
def ltHost (a b : Q) : Bool := decide (a < b)
def small : Array (Int × Int) := #[(-1,1),(-2,3),(-1,2),(0,1),(1,2),(2,3),(1,1)]
def main (args : List String) : IO Unit := do
  let p ← match args with | [p] => pure p | _ => throw (IO.userError "rational-host: expected table")
  let text ← IO.FS.readFile p
  let rows := ((text.replace "\r\n" "\n").splitOn "\n").toArray
  require (rows.size == 806 && rows[805]! == "") "coverage/final newline"
  let mut row := 0
  for ni in List.range 7 do
    for di in List.range 3 do
      let n := Int.ofNat ni-3; let d := Int.ofNat (di+1)
      let a ← raw n d
      let a2 ← raw (2*n) (2*d); let a3 ← raw (3*n) (3*d)
      let t ← fields rows[row]! ["U",toString n,toString d] 21
      let basic : List Q := [-a,a⁻¹,(a⁻¹)⁻¹,(d.toNat:Q),(n:Q),d.toNat • a,n • a]
      let ps := (List.range 5).map (fun k => a^k)
      let zs := (List.range 7).map (fun k => a^(Int.ofNat k-3))
      values t 3 (basic++ps++zs)
      require (t[22]! == bit (a == a2) && t[23]! == bit (a == a3)) "quotient representatives"
      require (a == a2 && a == a3 && (a⁻¹)⁻¹ == a) "involution/representative laws"
      row := row+1
  for ni in List.range 7 do
    for di in List.range 3 do
      let n := Int.ofNat ni-3; let d := Int.ofNat (di+1)
      let a ← raw n d
      for mi in List.range 7 do
        for ei in List.range 3 do
          let m := Int.ofNat mi-3; let e := Int.ofNat (ei+1)
          let b ← raw m e
          let t ← fields rows[row]! ["P",toString n,toString d,toString m,toString e] 7
          values t 5 [a+b,a-b,a*b,a/b]
          require (t[9]! == bit (leHost a b) && t[10]! == bit (ltHost a b) && t[11]! == bit (a == b)) "comparison values"
          require (ltHost a b == (leHost a b && !leHost b a)) "strict order law"
          require ((a == b) == (leHost a b && leHost b a)) "antisymmetry law"
          row := row+1
  for i in List.range 7 do
    for j in List.range 7 do
      for k in List.range 7 do
        let av := small[i]!; let bv := small[j]!; let cv := small[k]!
        let a ← raw av.1 av.2; let b ← raw bv.1 bv.2; let c ← raw cv.1 cv.2
        let t ← fields rows[row]! ["T",toString i,toString j,toString k] 6
        values t 4 [(a+b)+c,(a*b)*c,a*(b+c)]
        require (t[7]! == bit (leHost a b) && t[8]! == bit (leHost b c) && t[9]! == bit (leHost a c)) "triple order values"
        require ((a+b)+c == a+(b+c) && (a*b)*c == a*(b*c) && a*(b+c) == a*b+a*c) "ring laws"
        require (!(leHost a b && leHost b c) || leHost a c) "transitivity law"
        row := row+1
  require (row == 805) "final coverage"
  IO.println "RATIONAL HOST VERIFIED: 21 raw inputs, 42 scaled representatives, 441 pairs, 343 triples, 105 natural powers and 147 integer powers"

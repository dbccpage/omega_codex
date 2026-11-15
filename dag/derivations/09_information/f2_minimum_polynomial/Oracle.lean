import dag.derivations.«09_information».f2_minimum_polynomial.MinimumPolynomial
open WitnessedDifference FiniteHermitianization LocalCalculus F2MinimumPolynomial
set_option warn.classDefReducibility false
instance : Inhabited Q := ⟨0⟩
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
  Lean.Grind.Semiring.nsmul Lean.Grind.Ring.zsmul
  Lean.Grind.Semiring.npow Lean.Grind.Field.zpow

def require (b : Bool) (label : String) : IO Unit :=
  if b then pure () else throw (IO.userError ("ordered-calculus: " ++ label))
def raw (n d : Int) : IO Q :=
  if hd : 0 < d then pure (Q.mk ⟨n,d,hd⟩)
  else throw (IO.userError "ordered-calculus: positive raw denominator")
def fraction (s : String) : IO Q := do
  let (ns,ds) ← match s.splitOn "/" with
    | [n,d] => pure (n,d)
    | _ => throw (IO.userError "ordered-calculus: fraction fields")
  let n ← match ns.toInt? with
    | some n => pure n
    | none => throw (IO.userError "ordered-calculus: numerator")
  let d ← match ds.toNat? with
    | some d => pure d
    | none => throw (IO.userError "ordered-calculus: denominator")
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
def coefficients (code len : Nat) : List Q :=
  match len with
  | 0 => []
  | n+1 => Q.ofInt (Int.ofNat (code%3)-1) :: coefficients (code/3) n
def main (args : List String) : IO Unit := do
  let p ← match args with | [p] => pure p | _ => throw (IO.userError "ordered-calculus: expected table")
  let text ← IO.FS.readFile p
  let rows := ((text.replace "\r\n" "\n").splitOn "\n").toArray
  require (rows.size == 2170 && rows[2169]! == "") "coverage/final newline"
  let mut row := 0
  for len in List.range 4 do
    for code in List.range (3^len) do
      let cs := coefficients code len
      for xi in List.range 9 do
        let x ← raw (Int.ofNat xi-4) 4
        for hi in ([-2,-1,1,2] : List Int) do
          let h ← raw hi 16
          let y := polynomial cs x
          let d := polynomialDerivative cs x
          let q := (polynomial cs (x+h)-y)/h
          let t ← fields rows[row]! ["P",toString len,toString code,toString (Int.ofNat xi-4),toString hi] 4
          values t 5 [y,d,q,mag (q-d)]
          row := row+1
  for i in List.range 9 do
    for j in List.range 9 do
      let cs := coefficients i 2; let ds := coefficients j 2
      for xi in List.range 9 do
        let x ← raw (Int.ofNat xi-4) 4
        let y := polynomial cs x * polynomial ds x
        let d := polynomialDerivative cs x * polynomial ds x + polynomial cs x * polynomialDerivative ds x
        let t ← fields rows[row]! ["M",toString i,toString j,toString (Int.ofNat xi-4)] 2
        values t 4 [y,d]
        row := row+1
  require (row == 2169) "final coverage"
  IO.println "ORDERED CALCULUS VERIFIED: 1440 polynomial quotient rows and 729 product rows"

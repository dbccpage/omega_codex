import Lean
import MUBFullBridge.MatrixEvidence

/-! Decoder of the MUBW1 cell format. It rejects excess bytes, nonminimal base-128
digits, out-of-range locations and stored zero entries. Generated terms contain the
integer matrix entries. Acceptance of their numerical properties requires separate
kernel proofs. The deterministic H, T and Q arrays consume no transport bytes. -/
namespace MUBFullBridge.MatrixEvidence
open Lean Elab Term Meta

private structure Reader where
  bytes : ByteArray
  pos : Nat := 0

private abbrev Decoder := StateT Reader (Except String)

private def byte : Decoder Nat := do
  let r ← get
  let some b := r.bytes[r.pos]? | throw "matrix evidence truncated"
  set { r with pos := r.pos+1 }
  return b.toNat

private def varNat : Decoder Nat := do
  let mut n := 0
  for i in [:19] do
    let b ← byte
    if i == 18 && b ≥ 4 then throw "integer exceeds 128 bits"
    n := n + (b % 128) * 128^i
    if b < 128 then
      if i > 0 && b == 0 then throw "noncanonical integer"
      return n
  throw "integer exceeds 128 bits"

private def integer : Decoder Int := do
  let n ← varNat
  return if n % 2 == 0 then (n / 2 : Nat) else -((n / 2 + 1 : Nat) : Int)

private def sparse (m n : Nat) : Decoder Dense := do
  let nnz ← varNat
  if nnz > m*n then throw "too many entries for the matrix"
  let mut a := Array.replicate m (Array.replicate n ((0,0) : Gauss))
  let mut cursor := 0
  for _ in [:nnz] do
    let idx := cursor + (← varNat)
    if idx ≥ m*n then throw "sparse index outside matrix"
    let re ← integer
    let im ← integer
    if re == 0 && im == 0 then throw "noncanonical stored zero"
    a := a.modify (idx/n) (fun row => row.set! (idx%n) (re,im))
    cursor := idx+1
  return Dense.fromRows m n a

private def decodeBody : Decoder Payload := do
  for c in "MUBW1".toUTF8 do
    if (← byte) != c.toNat then throw "unrecognized matrix evidence header"
  let arc ← varNat
  let index ← varNat
  let lo ← varNat
  let hi ← varNat
  if arc ≥ 8 || lo ≥ hi || hi > 32768 then throw "invalid cell key"
  let selected ← (List.range 16).mapM fun _ => varNat
  if !decide selected.Nodup || !selected.all (· < 20) then throw "invalid selected row"
  let w ← sparse 12 8
  let pa ← sparse 12 4
  let v ← sparse 28 12
  let ph ← sparse 28 16
  let l ← sparse 12 70
  let a0 ← sparse 4 12
  let bounds : StageBounds := ⟨← varNat, ← varNat, ← varNat, ← varNat, ← varNat,
    ← varNat, ← varNat, ← varNat, ← (List.range 16).mapM fun _ => varNat⟩
  if !bounds.weights.all (0 < ·) then throw "weights must be positive"
  let state ← get
  if state.pos != state.bytes.size then throw "trailing matrix evidence bytes"
  return ⟨arc, index, lo, hi, selected, w, pa, v, ph, l, a0, measurementRows w,
    Dense.fromRows 1 12 #[traceRow w v], plueckerRows v, bounds⟩

def decodeMatrixEvidence (bytes : ByteArray) : Except String Payload :=
  (decodeBody.run ⟨bytes, 0⟩).map Prod.fst

def denseLit (a : Dense) : MetaM Expr := do
  let (width, words) := a.packWords
  let ns := Lean.mkConst ``Nat
  let pair := mkApp2 (Lean.mkConst ``Prod [0,0]) ns ns
  let rows := words.map fun (re,im) =>
    mkApp4 (Lean.mkConst ``Prod.mk [0,0]) ns ns (mkNatLit re) (mkNatLit im)
  let xs ← mkListLit pair rows
  let storage := mkApp2 (Lean.mkConst ``Entries.packed) (mkNatLit width) xs
  return mkApp3 (Lean.mkConst ``Dense.mk) (mkNatLit a.rows) (mkNatLit a.cols) storage

def payloadLit (p : Payload) (derive : Bool := false) : MetaM Expr := do
  let selected ← mkListLit (Lean.mkConst ``Nat) (p.selected.map mkNatLit)
  let zero := Dense.fromRows 0 0 #[]
  let derived := if derive then #[zero,zero,zero] else #[p.h20,p.t,p.q]
  let matrices ← (#[p.w,p.pA,p.v,p.pH,p.l,p.a0] ++ derived).mapM denseLit
  let b := p.bounds
  let weights ← mkListLit (Lean.mkConst ``Nat) (b.weights.map mkNatLit)
  let bounds := mkAppN (Lean.mkConst ``StageBounds.mk)
    ((#[b.deltaA,b.roundA,b.pA,b.rhoAP,b.rhoAW,b.pH,b.rhoHP,b.rhoHV].map mkNatLit).push weights)
  let literal := mkAppN (Lean.mkConst ``Payload.mk)
    (#[mkNatLit p.arc, mkNatLit p.index, mkNatLit p.lo, mkNatLit p.hi, selected] ++ matrices ++ #[bounds])
  return if derive then mkApp (Lean.mkConst ``Payload.derive) literal else literal

end MUBFullBridge.MatrixEvidence

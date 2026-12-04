import MUBFullBridge.MatrixEvidenceLoader

/-! Indexed access to the uncompressed MUBWS1 transport. Each shard contains at
most 64 complete records. The last offset must coincide with the end of the file.
The requested arc and original local row number are checked inside the record. -/
namespace MUBFullBridge.MatrixEvidence

private def wordLE (bytes : ByteArray) (k : Nat) : Except String Nat := do
  if k+4 > bytes.size then throw "truncated offset"
  return (bytes[k]!).toNat + 256*(bytes[k+1]!).toNat +
    65536*(bytes[k+2]!).toNat + 16777216*(bytes[k+3]!).toNat

def decodeMatrixShard (bytes : ByteArray) (arc first count index : Nat) : Except String Payload := do
  if bytes.extract 0 6 != "MUBWS1".toUTF8 then throw "invalid shard version"
  let n ← wordLE bytes 6
  if n == 0 || n > 64 || n != count || first % 64 != 0 then throw "wrong shard boundary"
  if index < first || first+n ≤ index then throw "index outside shard"
  let offsets ← (List.range (n+1)).mapM fun i => wordLE bytes (10+4*i)
  let start := 10+4*(n+1)
  if offsets.head? != some 0 || !((offsets.zip (offsets.drop 1)).all fun (a,b) => a < b) ||
      start + offsets.getLast! != bytes.size then throw "invalid shard offsets"
  let j := index-first
  let p ← decodeMatrixEvidence (bytes.extract (start+offsets[j]!) (start+offsets[j+1]!))
  if p.arc != arc || p.index != index then throw "record disagrees with shard slot"
  return p

/-- Uncompress one shard into memory. All record properties are checked from
the recovered numerical values or definitionally reconstructed entries. -/
def readShard (path : System.FilePath) : IO ByteArray := do
  if path.extension != some "zst" then return ← IO.FS.readBinFile path
  let proc ← IO.Process.spawn {
    cmd := "zstd"
    args := #["-qdc","--",path.toString]
    stdin := .null
    stdout := .piped }
  let raw ← proc.stdout.readBinToEnd
  if (← proc.wait) != 0 then throw (IO.userError s!"failed to decompress {path}")
  return raw

private structure Address where
  path : System.FilePath
  arc : Nat
  first : Nat
  count : Nat
  index : Nat
  deriving BEq

private initialize lastShard : IO.Ref (Option (System.FilePath × ByteArray)) ← IO.mkRef none
private initialize lastCell : IO.Ref (Option (Address × Payload)) ← IO.mkRef none

/-- Read an addressed witness once per cell. Two elaborators in the same module
can generate independent kernel comparisons from the same decoded integers. -/
def readAddressed (sourceFile file : String) (arc first count index : Nat) : IO Payload := do
  let some dir := (System.FilePath.mk sourceFile).parent | throw (IO.userError "missing source directory")
  let nearby := dir / ".." / "certs" / "matrix_evidence" / file
  let path ← if ← nearby.pathExists then IO.FS.realPath nearby
    else IO.FS.realPath ((← IO.currentDir) / "certs" / "matrix_evidence" / file)
  let key : Address := ⟨path,arc,first,count,index⟩
  if let some (previous,p) ← lastCell.get then
    if previous == key then return p
  let cached ← lastShard.get
  let bytes ← match cached with
    | some (q,bytes) => if path == q then pure bytes else readShard path
    | none => readShard path
  lastShard.set (some (path,bytes))
  match decodeMatrixShard bytes arc first count index with
  | .error msg => throw (IO.userError s!"invalid evidence in {path}: {msg}")
  | .ok p =>
    lastCell.set (some (key,p))
    return p

open Lean Elab Term

private def shardLit (file : String) (arc first count index : Nat) (derive : Bool) :
    TermElabM Expr := do
  let p ← readAddressed (← getFileName) file arc first count index
  liftM (payloadLit p derive)

elab "matrixShardPayload% " file:str arc:num first:num count:num index:num : term =>
  shardLit file.getString arc.getNat first.getNat count.getNat index.getNat false

elab "matrixShardSource% " file:str arc:num first:num count:num index:num : term =>
  shardLit file.getString arc.getNat first.getNat count.getNat index.getNat true

end MUBFullBridge.MatrixEvidence

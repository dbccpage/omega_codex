import Lean
import MUBFullBridge.CompactCoverCore

/-!
# Elaboration of the deposited interval data

This elaborator reads the canonical JSON beside the package, losslessly represents
its rational fields by natural number literals, and checks the inverse conversion.
The resulting proof terms use `Cover.block` and `Cover.join`. Each block's numerical
obligation reduces in the kernel.
-/
namespace MUBFullBridge.CompactCover

open Lean Elab Command Term Meta

private abbrev Decode := Except String

private def requireEq (label : String) (actual expected : Json) : Decode Unit := do
  unless actual == expected do throw s!"{label}: expected {expected.compress}, got {actual.compress}"

private def fraction (s : String) : Decode (Int × Nat) := do
  let [n, d] := s.splitOn "/" | throw s!"expected a fraction: {s}"
  let some n := n.toInt? | throw s!"invalid numerator: {n}"
  let some d := d.toNat? | throw s!"invalid denominator: {d}"
  if d == 0 then throw "zero denominator"
  return (n, d)

private def fractionText (n : Int) (d : Nat) : String :=
  let g := n.natAbs.gcd d
  s!"{n / (g : Int)}/{d / g}"

/-- Returns the exact scaled numerator, rejecting any lost remainder. -/
private def units (s : String) (den : Nat) (shift : Int := 0) : Decode Nat := do
  let (n, d) ← fraction s
  let k := n * den / d + shift
  if k < 0 || fractionText (k - shift) den != s then
    throw s!"fraction does not round trip at denominator {den}: {s}"
  return k.toNat

private def scalarNames := #["g_w", "e_w", "s_w_lo", "g_v", "e_v", "s_v_lo",
  "d_h", "d_t", "d_q", "z_max", "norm_l", "rem_e", "cube_upper_norm", "cube_upper_z2", "strict_margin"]

private def decodeRow (j : Json) : Decode (Array Nat) := do
  let mut fields := #[]
  let mut inverse : List (String × Json) := []
  for k in ["t_lo", "t_hi", "t_mid"] do
    let num ← (← j.getObjVal? (k ++ "_num")).getStr?
    let den ← (← j.getObjVal? (k ++ "_den")).getStr?
    let x ← units (num ++ "/" ++ den) grid grid
    fields := fields.push x
    let [n,d] := (fractionText ((x : Int) - grid) grid).splitOn "/" | throw "bad grid value"
    inverse := (k ++ "_num", toJson n) :: (k ++ "_den", toJson d) :: inverse
  let depth ← (← j.getObjVal? "depth").getNat?
  fields := fields.push depth
  inverse := [("depth", toJson depth), ("rank", toJson (16 : Nat)), ("k_dim", toJson (12 : Nat)),
    ("kind", toJson "cubic"), ("quad_lhs", Json.null)] ++ inverse
  for k in scalarNames do
    let den := if k == "cube_upper_z2" then scale^2 else scale
    let x ← units (← (← j.getObjVal? k).getStr?) den
    fields := fields.push x
    inverse := (k, toJson (fractionText x den)) :: inverse
  requireEq "row fields and inverse encoding" j (Json.mkObj inverse)
  return fields

private structure ArcData where
  rows : Array (Array Nat)
  peak : Nat

private def decode (input : String) : Decode (Array ArcData) := do
  let root ← Json.parse input
  let arcs ← (← root.getObjVal? "arcs").getArr?
  if arcs.size != 8 then throw "expected eight arcs"
  let mut out := #[]
  let mut total := 0
  let mut globalPeak := 0
  let mut maxDepth := 0
  let without (j : Json) (key : String) := j.setObjVal! key .null
  for i in [:8] do
    let j := arcs[i]!
    let js ← (← j.getObjVal? "subintervals").getArr?
    let rows ← js.mapM decodeRow
    let peak := rows.foldl (fun p r => max p r[16]!) 0
    let depth := rows.foldl (fun p r => max p r[3]!) 0
    let sign : Int := if i / 2 % 2 == 0 then 1 else -1
    let header := Json.mkObj [("l", toJson (i / 4)), ("sign", toJson sign),
      ("chart", toJson (if i % 2 == 0 then "East" else "West")), ("t_min", toJson "-1/1"),
      ("t_max", toJson "1/1"), ("subinterval_count", toJson rows.size), ("exceptional_count", toJson (0 : Nat)),
      ("max_depth_reached", toJson depth), ("endpoints_glued_contiguously", toJson true),
      ("fully_certified", toJson true), ("worst_cube_upper_norm", toJson (fractionText peak scale)),
      ("min_strict_margin", toJson (fractionText (scale / 8 - peak) scale)),
      ("subintervals", .null), ("exceptional_brackets", Json.arr #[])]
    requireEq s!"arc {i} header" (without j "subintervals") header
    total := total + rows.size
    globalPeak := max globalPeak peak
    maxDepth := max maxDepth depth
    out := out.push ⟨rows, peak⟩
  if total != 40922 || globalPeak != 12499406263806 then throw "incorrect deposited totals"
  let labels : List (List Int) := [[0,1], [0,-1], [1,1], [1,-1]]
  let metadata := Json.mkObj [("authority_effect", toJson "None"), ("schema", toJson "v_eq_iu_compact_cover_v1"),
    ("atlas_charts", toJson ["East","West"]), ("equal_sign_components", toJson labels),
    ("physical_cube_lower", toJson "1/8"), ("total_subintervals", toJson total),
    ("total_exceptional_brackets", toJson (0 : Nat)), ("max_depth_reached", toJson maxDepth),
    ("full_s1_gluing_verified", toJson true), ("worst_cube_upper_norm", toJson (fractionText globalPeak scale)),
    ("min_strict_margin", toJson (fractionText (scale / 8 - globalPeak) scale)), ("accepted", toJson true),
    ("payload_sha256", toJson "8c8083b3263a4529ad10a26d45011aeb6d01df0de9be09042985e067ac25be60"),
    ("arcs", .null)]
  requireEq "certificate metadata" (without root "arcs") metadata
  return out

private initialize loaded : IO.Ref (Option (System.FilePath × Array ArcData)) ← IO.mkRef none

private def loadDeposit (fileName : String) : IO (Array ArcData) := do
  let some dir := (System.FilePath.mk fileName).parent | throw (IO.userError "missing source directory")
  let nearby := dir / ".." / "certs" / "v_eq_iu_compact_cover.json"
  let candidate ← if ← nearby.pathExists then pure nearby
    else pure ((← IO.currentDir) / "certs" / "v_eq_iu_compact_cover.json")
  let path ← IO.FS.realPath candidate
  if let some (p, data) ← loaded.get then
    if p == path then return data
  match decode (← IO.FS.readFile path) with
  | .error s => throw (IO.userError s)
  | .ok data =>
    loaded.set (some (path, data))
    return data

/-- Exact row literals read directly from the certificate. -/
elab "depositedRows% " arc:num start:num count:num : term => do
  let data ← loadDeposit (← getFileName)
  let some a := data[arc.getNat]? | throwError "invalid arc"
  let rows := a.rows.extract start.getNat (start.getNat + count.getNat)
  if rows.size != count.getNat then throwError "invalid block"
  let xs := rows.toList.map fun r => mkAppN (mkConst ``Row.mk) (r.map mkNatLit)
  mkListLit (mkConst ``Row) xs

/-- Emit a bounded kernel reduction for each block and join adjacent blocks in order. -/
elab "depositArc " i:num " as " id:ident : command => do
  let data ← loadDeposit (← getFileName)
  let some arc := data[i.getNat]? | throwError "invalid arc"
  let blockSize := 64
  let num := fun n : Nat => Syntax.mkNumLit (toString n)
  let mut leaves : Array (TSyntax `term) := #[]
  for k in [:(arc.rows.size + blockSize - 1) / blockSize] do
    let start := k * blockSize
    let block := arc.rows.extract start (start + blockSize)
    let a := num block[0]![0]!
    let b := num block.back![1]!
    let n := num block.size
    let p := num (block.foldl (fun acc r => max acc r[16]!) 0)
    let off := num start
    let name := mkIdent (id.getId.appendAfter s!"_block{k}")
    elabCommand (← `(private noncomputable def $name : Cover $a $b $n $p :=
      Cover.block (depositedRows% $i $off $n) (by decide +kernel)))
    leaves := leaves.push (← `($name))
  while leaves.size > 1 do
    let mut level := #[]
    for j in [:(leaves.size + 1) / 2] do
      let x := leaves[2*j]!
      if let some y := leaves[2*j+1]? then
        level := level.push (← `(Cover.join $x $y))
      else level := level.push x
    leaves := level
  let result := leaves[0]!
  let n := num arc.rows.size
  let p := num arc.peak
  elabCommand (← `(noncomputable def $id : Cover 0 32768 $n $p := $result))

end MUBFullBridge.CompactCover

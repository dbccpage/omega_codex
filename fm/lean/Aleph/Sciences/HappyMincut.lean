/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Relativity/HappyMincut.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/
/-!
# Entropy versus minimal cut on one finite HaPPY patch

Milestone 8, sub-derivation 8.3 of `dag/derivations/08_spine/milestones/top_ten_milestones.md`.
Lean 4.33 core only, no imports. Moved from TFQM `lean4/FrontierHappyMincut.lean` at
`theory_of_finite_quantum_mechanics@d289fd1` (node `ADS-HAPPY-ENTROPY-MINCUT-TARGET`); the
definitions and the two theorem statements are unchanged, only the namespace is new.

Terms (all supplied, none derived here):
* the patch: one central pentagon joined along its 5 edges to five outer pentagons, each a
  copy of the five-qubit code `XZZXI` and cyclic shifts, every bulk leg fixed in `|0_L⟩`;
  20 dangling boundary legs, numbered `4 k + j` for outer block `k` and leg `j`;
* Pauli operators on 20 qubits as 40-bit integers (`bit 2q` = `X_q`, `bit 2q+1` = `Z_q`);
* entropy of a boundary interval `A` of the stabilizer state, in bits, as
  `rank(G restricted to A) − |A|` over `GF(2)`. This formula for stabilizer states is a term
  taken from the stabilizer literature, not derived in this file;
* min cut: the least number of bonds cut by a surface that separates `A` from its complement in
  the six-node star graph, written as a closed formula over the two choices for the central
  node (`intervalMincut`). The Rust check compares it with search over all 64 assignments.

Theorems, by `decide`:
* `boundary_stabilizer_commutes_and_full_rank_20`: the 20 generators commute pairwise and have
  `GF(2)` rank 20.
* `happy_patch_380_intervals_entropy_vs_mincut`: of the 380 contiguous intervals (start 0..19,
  length 1..19), 340 have entropy = min cut, 40 have entropy + 1 = min cut, and all have
  entropy ≤ min cut. The 40 deficits are kept as controls: this is not an equality for every
  interval, and nothing here is a statement about the continuum RT formula, which stays imported
  (`ADS-RT-2006-SOURCE`), or about a toy-to-duality bridge (`ADS-HAPPY-TOY-NOT-DUALITY-GAP`).
-/

namespace BlackHoles.HappyMincut

/-- A 20-qubit Pauli operator represented as a 40-bit symplectic integer (`bit 2q` = `X_q`,
`bit 2q+1` = `Z_q`). -/
def setXZ (q x z : Nat) : Nat :=
  (if x == 1 then 1 <<< (2 * q) else 0) ||| (if z == 1 then 1 <<< (2 * q + 1) else 0)

/-- The 3 local boundary stabilizer generators on the 4 dangling legs `(0, 1, 2, 3)` of an outer
pentagon whose internal leg is `I`:
- `g2 = I X Z Z X` -> `X Z Z X`
- `g1 * g3 = I Z Y Y Z` -> `Z Y Y Z`
- `g4 * g5 = I Y Z Y I` -> `Y Z Y I` -/
def localBlock3 : List (List (Nat × Nat)) :=
  [ [(1,0), (0,1), (0,1), (1,0)],
    [(0,1), (1,1), (1,1), (0,1)],
    [(1,1), (0,1), (1,1), (0,0)] ]

/-- Operator pushed from internal leg `0` of an outer pentagon to its 4 boundary legs:
- `X` on leg 0 pushes via `g1 = X Z Z X I` to `Z Z X I`
- `Z` on leg 0 pushes via `g4 = Z X I X Z` to `X I X Z` -/
def pushXBlock : List (Nat × Nat) := [(0,1), (0,1), (1,0), (0,0)]
def pushZBlock : List (Nat × Nat) := [(1,0), (0,0), (1,0), (0,1)]

/-- The 5 stabilizer generators of the central pentagon (with bulk leg fixed in `|0_L⟩`):
`XZZXI`, `IXZZX`, `XIXZZ`, `ZXIXZ`, `ZZZZZ`. -/
def centralGens5 : List (List (Nat × Nat)) :=
  [ [(1,0), (0,1), (0,1), (1,0), (0,0)],
    [(0,0), (1,0), (0,1), (0,1), (1,0)],
    [(1,0), (0,0), (1,0), (0,1), (0,1)],
    [(0,1), (1,0), (0,0), (1,0), (0,1)],
    [(0,1), (0,1), (0,1), (0,1), (0,1)] ]

def encodeLocalGen (k : Nat) (pat : List (Nat × Nat)) : Nat :=
  (List.range 4).foldl
    (fun acc j =>
      let (x, z) := pat.getD j (0, 0)
      acc ^^^ setXZ (4 * k + j) x z)
    0

def encodeCentralGen (cpat : List (Nat × Nat)) : Nat :=
  (List.range 5).foldl
    (fun acc k =>
      let (cx, cz) := cpat.getD k (0, 0)
      let afterX :=
        if cx == 1 then acc ^^^ encodeLocalGen k pushXBlock else acc
      if cz == 1 then afterX ^^^ encodeLocalGen k pushZBlock else afterX)
    0

/-- All 20 stabilizer generators of the 20-qubit boundary state. -/
def boundaryGens20 : List Nat :=
  ((List.range 5).flatMap fun k => localBlock3.map (encodeLocalGen k)) ++
  (centralGens5.map encodeCentralGen)

/-- Symplectic commutation check on 20 qubits. -/
def commutes20 (u v : Nat) : Bool :=
  let s := (List.range 20).foldl
    (fun acc q =>
      let ux := (u >>> (2 * q)) &&& 1
      let uz := (u >>> (2 * q + 1)) &&& 1
      let vx := (v >>> (2 * q)) &&& 1
      let vz := (v >>> (2 * q + 1)) &&& 1
      acc + ((ux * vz) ^^^ (uz * vx)))
    0
  s % 2 == 0

/-- Gaussian elimination over `GF(2)` using explicit `(pivotBit, row)` echelon reduction. -/
def firstSetBit40 (r : Nat) : Nat :=
  ((List.range 40).find? (fun b => ((r >>> b) &&& 1) == 1)).getD 0

def insertPivotBasis (basis : List (Nat × Nat)) (r : Nat) : List (Nat × Nat) :=
  let rRed := basis.foldl
    (fun cur (p, b) => if ((cur >>> p) &&& 1) == 1 then cur ^^^ b else cur)
    r
  if rRed == 0 then basis
  else basis ++ [(firstSetBit40 rRed, rRed)]

def gf2Rank (rows : List Nat) : Nat :=
  (rows.foldl insertPivotBasis []).length

def inContiguousInterval (start len q : Nat) : Bool :=
  ((q + 20 - start) % 20) < len

/-- 40-bit symplectic bitmask selecting the qubits in the contiguous interval `(start, len)`. -/
def intervalBitmask40 (start len : Nat) : Nat :=
  (List.range 20).foldl
    (fun acc q =>
      if inContiguousInterval start len q then acc ||| (3 <<< (2 * q)) else acc)
    0

/-- Entanglement entropy `S(A) = rank(G|_A) - |A|` in bits for the contiguous interval `(start, len)`. -/
def intervalEntropy (start len : Nat) : Nat :=
  let mask40 := intervalBitmask40 start len
  let rows := boundaryGens20.map (fun r => r &&& mask40)
  gf2Rank rows - len

/-- Minimal number of tensor-network bonds cut by a surface separating the contiguous boundary
interval `(start, len)` from its complement in the 6-pentagon star graph. -/
def intervalMincut (start len : Nat) : Nat :=
  let a := (List.range 5).map fun k =>
    ((List.range 4).filter fun j => inContiguousInterval start len (4 * k + j)).length
  let costForCentral (sC : Nat) : Nat :=
    (List.range 5).foldl
      (fun acc k =>
        let ak := a.getD k 0
        let c0 := ak + (if 0 != sC then 1 else 0)
        let c1 := (4 - ak) + (if 1 != sC then 1 else 0)
        acc + min c0 c1)
      0
  min (costForCentral 0) (costForCentral 1)

def allIntervals380 : List (Nat × Nat) :=
  (List.range 20).flatMap fun start =>
    ((List.range 19).map (· + 1)).map fun len => (start, len)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem boundary_stabilizer_commutes_and_full_rank_20 :
    boundaryGens20.length = 20 ∧
    (boundaryGens20.all fun u => boundaryGens20.all fun v => commutes20 u v) = true ∧
    gf2Rank boundaryGens20 = 20 := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
/-- Across all 380 nontrivial contiguous intervals `(start, len)`, `340` satisfy `S(A) = mincut(A)`
and `40` satisfy `S(A) + 1 = mincut(A)`. -/
theorem happy_patch_380_intervals_entropy_vs_mincut :
    allIntervals380.length = 380 ∧
    (allIntervals380.filter fun (s, l) => intervalEntropy s l == intervalMincut s l).length = 340 ∧
    (allIntervals380.filter fun (s, l) => intervalEntropy s l + 1 == intervalMincut s l).length = 40 ∧
    (allIntervals380.all fun (s, l) => decide (intervalEntropy s l ≤ intervalMincut s l)) = true := by
  decide

end BlackHoles.HappyMincut

import WitnessedDifference.DropOneImports

/-!
# M1: the cheap gate set from booked phases

Attack-plan milestone M1 ("which booked phases keep a presentation cheap to simulate").
Inputs already on main (DER-262, `WitnessedDifference.DropOneImports`): the half step of the
swap `halfStep1 = 2V`, `V = ((1 + i) I + (1 - i) S) / 2`, and the Gaussian integers. The one
new input is the quarter turn `P = diag(1, i)`, the half step of the half turn `Z = diag(1, -1)`.

Every matrix is carried at scale 2 with Gaussian-integer entries (`2M`), so no `√2` appears.
A product of two scale-2 matrices is divided by 2 (`mul2`); `clifford_closed` checks that the
division is exact on every product used.

Results (all by `decide`, Lean 4.33 core):
* `pvp_eq_zeta8_hadamard`: `P V P = ζ8 H`. At scale 2 both sides are `(1 + i) [[1, 1], [1, -1]]`;
  the entry `(1 + i) / 2` is `ζ8 / √2`. `zeta8_hadamard_square`: `(ζ8 H)^2 = i I`.
* `clifford_card`: the matrices reached from `I` by right multiplication with `V` and `P`,
  taken up to the units `±1, ±i`, number exactly 24. `clifford_closed`: the list is closed under
  both generators; `clifford_words`: each entry is the value of its recorded word;
  `clifford_unitary`: each is unitary; `clifford_not_proportional`: no two are proportional
  over `Q(i)`, hence no complex phase identifies two of them (the entries lie in `Q(i)`, so any
  scalar relating them lies in `Q(i)`). `clifford_raw_card`: without the quotient, 96 = 24 × 4.
* `pointing_rays_distinct`, `clifford_permutes_pointing_rays`, `clifford_faithful_on_rays`,
  `pointing_orbit_is_six`: the six rays `(1,0), (0,1), (1,±1), (1,±i)` are permuted by every
  element, the 24 elements give 24 distinct permutations, and the orbit of `(1, 0)` is all six.
* `drop_quarter_turn`, `drop_half_swap`: replacing `P` by `Z`, or `V` by the swap, leaves 8
  classes; `only_V`, `only_P`: each generator alone gives 4.

Admissions: `S0_lean_core_host`; the carriers of DER-262 (`GaussInt`, `M2`); scale-2 cleared
denominators; equality up to phase read as equality up to the units `±1, ±i` (justified for
this list by `clifford_not_proportional`); rays as Gaussian pairs up to `Q(i)` scalars
(`Par`-style cross test). Not claimed: any statement about simulation cost (that is M3), any
statement about `√2` or real numbers, any import of the group from outside the ledger.
-/

open WitnessedDifference.ClassicalCorner (GaussInt)
open WitnessedDifference.DropOneImports

namespace CheapPhases.M1

/-- The two booked generators: the half swap `V` and the quarter turn `P`. -/
inductive Gen | V | P
deriving DecidableEq, Repr

/-- The quarter turn `P = diag(1, i)` and the half turn `Z = diag(1, -1)` (scale 1). -/
def pGate : M2 GaussInt := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩
def zGate : M2 GaussInt := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩
def two : GaussInt := ⟨2, 0⟩
def four : GaussInt := ⟨4, 0⟩
/-- `2 I`, the identity at scale 2. -/
def id2 : M2 GaussInt := M2.smul two idG

/-- `ζ8 H` at scale 2: `(1 + i) [[1, 1], [1, -1]]`. -/
def zeta8H : M2 GaussInt := ⟨⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨-1, -1⟩⟩

/-- `P V P = ζ8 H` (the scale-1 `P` twice around the scale-2 `V`). -/
theorem pvp_eq_zeta8_hadamard : pGate * halfStep1 * pGate = zeta8H := by decide +kernel

/-- `(ζ8 H)^2 = i I` and `ζ8 H` is unitary (scale 2, so both read with the factor 4). -/
theorem zeta8_hadamard_square :
    zeta8H * zeta8H = M2.smul ⟨0, 4⟩ idG ∧ zeta8H.adj * zeta8H = M2.smul four idG := by decide +kernel

/-- Generators at scale 2. -/
def genMat : Gen → M2 GaussInt
  | .V => halfStep1
  | .P => M2.smul two pGate

def halveG (z : GaussInt) : GaussInt := ⟨z.re / 2, z.im / 2⟩
def evenG (z : GaussInt) : Bool := z.re % 2 == 0 && z.im % 2 == 0
def halve (A : M2 GaussInt) : M2 GaussInt := ⟨halveG A.a, halveG A.b, halveG A.c, halveG A.d⟩
def evenM (A : M2 GaussInt) : Bool := evenG A.a && evenG A.b && evenG A.c && evenG A.d
/-- Product of two scale-2 matrices, returned at scale 2. -/
def mul2 (A B : M2 GaussInt) : M2 GaussInt := halve (A * B)

def isZero (z : GaussInt) : Bool := z.re == 0 && z.im == 0
/-- The unit `u ∈ {1, i, -1, -i}` that puts `u z` in the half-open first quadrant. -/
def unitFor (z : GaussInt) : GaussInt :=
  if z.re > 0 && z.im ≥ 0 then ⟨1, 0⟩
  else if -z.im > 0 && z.re ≥ 0 then ⟨0, 1⟩
  else if -z.re > 0 && -z.im ≥ 0 then ⟨-1, 0⟩
  else ⟨0, -1⟩
/-- Representative of `A` up to the units: the first nonzero entry is put in the quadrant. -/
def canon (A : M2 GaussInt) : M2 GaussInt :=
  let z := if !isZero A.a then A.a else if !isZero A.b then A.b else if !isZero A.c then A.c else A.d
  M2.smul (unitFor z) A

/-- Value of a word, read left to right from `I`. -/
def evalWord (w : List Gen) : M2 GaussInt := w.foldl (fun m g => mul2 m (genMat g)) id2

/-- One breadth-first round over a generator list, keeping one word per class. -/
def stepWith (gm : Gen → M2 GaussInt) (gens : List Gen) (seen : List (List Gen × M2 GaussInt)) :
    List (List Gen × M2 GaussInt) :=
  seen.foldl (fun acc e => gens.foldl (fun acc g =>
    let m := canon (mul2 e.2 (gm g))
    if acc.any (fun f => f.2 == m) then acc else acc ++ [(e.1 ++ [g], m)]) acc) seen

def closureWith (gm : Gen → M2 GaussInt) (gens : List Gen) :
    Nat → List (List Gen × M2 GaussInt) → List (List Gen × M2 GaussInt)
  | 0, s => s
  | n + 1, s =>
    let s' := stepWith gm gens s
    if s'.length == s.length then s else closureWith gm gens n s'

def clWith (gm : Gen → M2 GaussInt) (gens : List Gen) : List (List Gen × M2 GaussInt) :=
  closureWith gm gens 30 [([], id2)]

/-- The classes reached from `I` with `V` and `P`. -/
def clifford : List (List Gen × M2 GaussInt) := clWith genMat [.V, .P]

theorem clifford_card : clifford.length = 24 := by decide +kernel

/-- Closed under both generators, with exact halving on every product. -/
theorem clifford_closed :
    clifford.all (fun e => [Gen.V, Gen.P].all (fun g =>
      evenM (e.2 * genMat g) && clifford.any (fun f => f.2 == canon (mul2 e.2 (genMat g))))) = true := by
  decide +kernel

/-- Each entry is the class of its recorded word. -/
theorem clifford_words : clifford.all (fun e => canon (evalWord e.1) == e.2) = true := by decide +kernel

/-- Each entry is unitary: `(2M)^H (2M) = 4 I`. -/
theorem clifford_unitary : clifford.all (fun e => e.2.adj * e.2 == M2.smul four idG) = true := by
  decide +kernel

/-- `A` and `B` are proportional over `Q(i)`: every 2x2 minor of the entry pairs vanishes. -/
def propB (A B : M2 GaussInt) : Bool :=
  let x := [A.a, A.b, A.c, A.d]
  let y := [B.a, B.b, B.c, B.d]
  (List.range 4).all (fun k => (List.range 4).all (fun l =>
    x.getD k ⟨0, 0⟩ * y.getD l ⟨0, 0⟩ == x.getD l ⟨0, 0⟩ * y.getD k ⟨0, 0⟩))

def pairsDistinct {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !r x y) && pairsDistinct r xs

/-- No two of the 24 are proportional, so no complex phase identifies two of them. -/
theorem clifford_not_proportional : pairsDistinct propB (clifford.map (·.2)) = true := by decide +kernel

/-! ## The six pointing rays -/

def g (re im : Int) : GaussInt := ⟨re, im⟩
/-- `|0>, |1>, |+>, |->, |+i>, |-i>` as Gaussian pairs, unnormalised. -/
def rays : List V2 :=
  [(g 1 0, g 0 0), (g 0 0, g 1 0), (g 1 0, g 1 0), (g 1 0, g (-1) 0), (g 1 0, g 0 1), (g 1 0, g 0 (-1))]

def parB (u v : V2) : Bool := u.1 * v.2 == u.2 * v.1

/-- Index of the pointing ray parallel to `u`, or 6 if none. -/
def rayIndex (u : V2) : Nat := ((rays.zip (List.range 6)).find? (fun p => parB u p.1)).map (·.2) |>.getD 6

/-- The permutation of the six rays induced by `M`. -/
def rayPerm (M : M2 GaussInt) : List Nat := rays.map (fun r => rayIndex (mulVecG M r))

theorem pointing_rays_distinct : pairsDistinct parB rays = true := by decide +kernel

/-- Every element sends each pointing ray to a pointing ray, bijectively. -/
theorem clifford_permutes_pointing_rays :
    clifford.all (fun e => (rayPerm e.2).all (· < 6) && pairsDistinct (· == ·) (rayPerm e.2)) = true := by
  decide +kernel

/-- The 24 elements give 24 distinct permutations. -/
theorem clifford_faithful_on_rays : pairsDistinct (· == ·) (clifford.map (fun e => rayPerm e.2)) = true := by
  decide +kernel

/-- The orbit of `(1, 0)` is all six rays. -/
theorem pointing_orbit_is_six :
    (List.range 6).all (fun k => clifford.any (fun e => (rayPerm e.2).head? == some k)) = true := by
  decide +kernel

/-! ## Raw count and drop-one checks -/

def stepRaw (gens : List (M2 GaussInt)) (seen : List (M2 GaussInt)) : List (M2 GaussInt) :=
  seen.foldl (fun acc e => gens.foldl (fun acc m =>
    let p := mul2 e m
    if acc.any (fun f => f == p) then acc else acc ++ [p]) acc) seen
def closureRaw (gens : List (M2 GaussInt)) : Nat → List (M2 GaussInt) → List (M2 GaussInt)
  | 0, s => s
  | n + 1, s => let s' := stepRaw gens s; if s'.length == s.length then s else closureRaw gens n s'

/-- Without the quotient the group has 96 = 24 × 4 elements; its scalars are `±1, ±i`. -/
theorem clifford_raw_card : (closureRaw [halfStep1, M2.smul two pGate] 40 [id2]).length = 96 := by
  decide +kernel

/-- Generator maps with one half step replaced by the full step it squares to. -/
def genHalfTurn : Gen → M2 GaussInt
  | .V => halfStep1
  | .P => M2.smul two zGate
def genSwap : Gen → M2 GaussInt
  | .V => M2.smul two swapG
  | .P => M2.smul two pGate

theorem drop_quarter_turn : (clWith genHalfTurn [.V, .P]).length = 8 := by decide +kernel
theorem drop_half_swap : (clWith genSwap [.V, .P]).length = 8 := by decide +kernel
theorem only_V : (clWith genMat [.V]).length = 4 := by decide +kernel
theorem only_P : (clWith genMat [.P]).length = 4 := by decide +kernel

end CheapPhases.M1

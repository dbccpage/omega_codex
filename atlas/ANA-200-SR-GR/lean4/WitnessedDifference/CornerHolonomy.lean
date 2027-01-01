/- Imported so that this repository carries its own Lean evidence.
   Original sha256: c4ebaac118bdcce70b11b64058eab90c05800715e7394491b7ad1a06eeaa3f8f (bytes as found)
   Imported on    : 2027-01-01
   Source         : fm/lean/Aleph/WitnessedDifference/CornerHolonomy.lean
   Module         : WitnessedDifference.CornerHolonomy
   Changes        : line endings as delivered by the GitHub text resource (LF); no declaration, proof or comment edited.
   AuthorityEffect: None. -/
/-!
# Curvature as a frame that comes back turned: the cube corner (Joint D)

`DiscreteGaussBonnet` (DER-53) separates cochain curvature `d_1 ω` (scale-linear, summing to
zero on closed 2-cycles) from the Regge hinge deficit (scale-free, summing to `6 χ` in its
units), and leaves open how a deficit shows up as a map. This module carries the first step
with integer matrices only.

A frame is carried over the surface of a cube. Inside a face nothing turns it. Crossing the
fold between two faces turns it by the quarter turn about the fold line that takes the first
face's normal to the second's (the transport of the flattened strip, read back in space). The
frame carried once around a loop is the holonomy. A loop around a corner is taken
counterclockwise seen from outside the cube unless it is called clockwise.

## Results

* `fold_rule`: for any two adjacent faces, the quarter turn about the fold line `n × m` takes
  the first normal `n` to the second `m`, crossing back gives its transpose, and it is one of
  the six quarter turns about the coordinate lines.
* `corner_holonomy_turns`: around the corner where the faces `x = 1`, `y = 1`, `z = 1` meet, the
  holonomy `H` fixes the normal of the starting face and turns its tangent plane by a quarter
  turn (`e_y ↦ e_z`, `e_z ↦ −e_y`); `H ≠ 1`, `H² ≠ 1`, `H⁴ = 1`.
* `deficit_as_turn`: with the loop counterclockwise seen from outside, `H = qx`, one quarter
  turn about the face normal `e_x` in the positive sense (`e_y ↦ e_z`). Three squares meet at
  the corner, one short of the four of a flat vertex, and `deficit 3 = 1`; reading, no theorem:
  the deficit of one quarter turn is read as the turn `H` itself, sign included, for loops
  taken counterclockwise seen from outside.
* `fold_holonomy_trivial`: by the fold rule, crossing the fold between `x = 1` and `y = 1` back
  is the transpose `qzInv` of crossing it out, and `qzInv · qz = 1`. A loop around a point of
  that fold away from the corners crosses it out and back (reading, no theorem), so its
  holonomy is `1`.
* `ccw_corner_loops_on_face`, `every_corner_loop`: counterclockwise, the loops around all four
  corners of the face `x = 1`, started on that face, give the same turn `qx`; at every corner of
  the cube and from each of its three faces the counterclockwise loop gives the positive
  quarter turn about the starting normal, and the clockwise loop its transpose.
* `clockwise_loop_inverse`: the corner `(1, −1, 1)` traversed the other way (clockwise, faces
  `x = 1 → y = −1 → z = 1`) gives the inverse turn `H' = qx³ = Hᵀ`, `H · H' = 1`, `H' ≠ H`.
* `cubeTurns_closed`, `face_stabiliser`, `xTurns_commute`, `fixing_ex_is_x_turn`,
  `face_holonomies_commute`: the 24 frame maps that permute the coordinate axes with signs
  are pairwise distinct, contain `1` and are closed under the six quarter turns about the
  coordinate lines, so every product of those turns is among them; the ones fixing `e_x` are
  the four powers of `qx`, and these commute. So any two products of the six turns that fix `e_x` commute. Every fold
  crossing of the cube is one of the six turns (`fold_rule`). Reading, no theorem: a loop based
  on the face `x = 1` is a sequence of fold crossings that brings its normal `e_x` back, so the
  holonomies based on that face commute.
* `hinges_do_not_commute`, `two_hinge_product_axis`: two quarter-turn hinges along different lines
  (`z` and `x`) do not commute, and the product of the two hinge turns sends no coordinate axis
  to itself or to its negative; it is a turn of order three about the diagonal `(1, −1, 1)`.
  `d_1 ω` adds; these compose.
* `cube_turn_count` (supplied counts): summing the turn deficit `4 − k_v` (in quarter turns,
  `k_v` squares at the vertex) with the supplied counts for the plain cube
  (`V = 8, E = 12, F = 6`) and its 2×2 subdivision (`V = 26, E = 48, F = 24`) gives `8 = 4 χ`
  both times, with `χ = V − E + F = 2`. The theorem is arithmetic on those counts. Reading, no
  theorem: the added vertices are fold points (holonomy `1`, `fold_holonomy_trivial` for one
  fold) and face centres (a loop there crosses no fold).
* Scale (reading, no theorem): no transport matrix reads a length, so the holonomy of the cube
  of side `s` is the same for every `s`, against the linear scaling of `d_1 ω`
  (`cochain_curvature_linear_scaling` in DER-53).

Layer: structural obstruction on a declared finite frame transport; no physical reading. The
fold rule (quarter turn about the shared line) is the receipt; it is the transport of the
flattened strip of two squares.

## Receipts

* `S0_lean_core_host`: Lean 4.33 core; every theorem here uses no axioms.
* `fold_transport_receipt`: crossing a fold turns the frame by the quarter turn about the fold
  line taking one face normal to the next; inside a face the frame is not turned.
* Integer 3 × 3 matrices as frames; the cube's faces are axis planes.
-/

namespace WitnessedDifference.CornerHolonomy

/-- A 3 × 3 integer matrix, row by row. -/
structure M3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int
  deriving DecidableEq, Repr

/-- A vector with three integer coordinates. -/
structure V3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

namespace M3

def one : M3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

/-- `mul A B` is `A · B`: apply `B` first. -/
def mul (A B : M3) : M3 :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21 + A.a13 * B.a31,
   A.a11 * B.a12 + A.a12 * B.a22 + A.a13 * B.a32,
   A.a11 * B.a13 + A.a12 * B.a23 + A.a13 * B.a33,
   A.a21 * B.a11 + A.a22 * B.a21 + A.a23 * B.a31,
   A.a21 * B.a12 + A.a22 * B.a22 + A.a23 * B.a32,
   A.a21 * B.a13 + A.a22 * B.a23 + A.a23 * B.a33,
   A.a31 * B.a11 + A.a32 * B.a21 + A.a33 * B.a31,
   A.a31 * B.a12 + A.a32 * B.a22 + A.a33 * B.a32,
   A.a31 * B.a13 + A.a32 * B.a23 + A.a33 * B.a33⟩

def act (A : M3) (v : V3) : V3 :=
  ⟨A.a11 * v.x + A.a12 * v.y + A.a13 * v.z,
   A.a21 * v.x + A.a22 * v.y + A.a23 * v.z,
   A.a31 * v.x + A.a32 * v.y + A.a33 * v.z⟩

def transpose (A : M3) : M3 := ⟨A.a11, A.a21, A.a31, A.a12, A.a22, A.a32, A.a13, A.a23, A.a33⟩

def det (A : M3) : Int :=
  A.a11 * (A.a22 * A.a33 - A.a23 * A.a32) - A.a12 * (A.a21 * A.a33 - A.a23 * A.a31) +
    A.a13 * (A.a21 * A.a32 - A.a22 * A.a31)

/-- A frame map: orthogonal with determinant one. -/
def IsTurn (A : M3) : Prop := mul (transpose A) A = one ∧ det A = 1

instance (A : M3) : Decidable (IsTurn A) := by unfold IsTurn; infer_instance

end M3

open M3

def ex : V3 := ⟨1, 0, 0⟩
def ey : V3 := ⟨0, 1, 0⟩
def ez : V3 := ⟨0, 0, 1⟩
def neg (v : V3) : V3 := ⟨-v.x, -v.y, -v.z⟩

/-- Quarter turn about the `z` line: `e_x ↦ e_y`, `e_y ↦ −e_x`. -/
def qz : M3 := ⟨0, -1, 0, 1, 0, 0, 0, 0, 1⟩
/-- Quarter turn about the `x` line: `e_y ↦ e_z`, `e_z ↦ −e_y`. -/
def qx : M3 := ⟨1, 0, 0, 0, 0, -1, 0, 1, 0⟩
/-- Quarter turn about the `y` line: `e_z ↦ e_x`, `e_x ↦ −e_z`. -/
def qy : M3 := ⟨0, 0, 1, 0, 1, 0, -1, 0, 0⟩

/-- The fold transports are frame maps and carry each face normal to the next. -/
theorem fold_transports :
    IsTurn qz ∧ IsTurn qx ∧ IsTurn qy ∧
      act qz ex = ey ∧ act qx ey = ez ∧ act qy ez = ex := by decide

/-- Holonomy around the corner `(1, 1, 1)`: faces `x = 1 → y = 1 → z = 1 → x = 1`. -/
def cornerHol : M3 := mul qy (mul qx qz)

def pow4 (A : M3) : M3 := mul A (mul A (mul A A))

/-- The corner turns the frame by a quarter turn about the starting face's normal. -/
theorem corner_holonomy_turns :
    IsTurn cornerHol ∧ act cornerHol ex = ex ∧ act cornerHol ey = ez ∧
      act cornerHol ez = neg ey ∧ cornerHol ≠ one ∧ mul cornerHol cornerHol ≠ one ∧
      pow4 cornerHol = one := by decide

/-- The inverse quarter turn about `z`: by the fold rule, the same fold crossed back. -/
def qzInv : M3 := transpose qz

/-- Crossing the fold between `x = 1` and `y = 1` out (`qz`) and back (`qzInv`, its transpose)
composes to one, in either order. -/
theorem fold_holonomy_trivial : mul qzInv qz = one ∧ mul qz qzInv = one := by decide

/-- Quarter turn about the `x` line the other way (`e_z ↦ e_y`). -/
def qxInv : M3 := transpose qx

/-! ## The fold rule and the direction of a corner loop -/

/-- Membership decided by comparing entries, so that `decide` needs no axioms. -/
def Among (A : M3) : List M3 → Prop
  | [] => False
  | B :: l => A = B ∨ Among A l

instance decAmong (A : M3) : (l : List M3) → Decidable (Among A l)
  | [] => isFalse fun h => h
  | B :: l =>
    have := decAmong A l
    inferInstanceAs (Decidable (A = B ∨ Among A l))

theorem among_mem {A : M3} : {l : List M3} → Among A l → A ∈ l
  | [], h => h.elim
  | B :: l, h => h.elim (fun e => e ▸ List.Mem.head l) fun h => List.Mem.tail B (among_mem h)

/-- No entry occurs twice, decided by comparing entries. -/
def Distinct : List M3 → Prop
  | [] => True
  | A :: l => ¬ Among A l ∧ Distinct l

instance decDistinct : (l : List M3) → Decidable (Distinct l)
  | [] => isTrue trivial
  | A :: l =>
    have := decDistinct l
    inferInstanceAs (Decidable (¬ Among A l ∧ Distinct l))

def cross (u v : V3) : V3 := ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩
def dot (u v : V3) : Int := u.x * v.x + u.y * v.y + u.z * v.z

/-- The quarter turn about the unit axis `u` in the positive sense: `v ↦ u × v` on the plane
normal to `u`, `u` fixed. -/
def quarter (u : V3) : M3 :=
  ⟨u.x * u.x, u.x * u.y - u.z, u.x * u.z + u.y,
   u.y * u.x + u.z, u.y * u.y, u.y * u.z - u.x,
   u.z * u.x - u.y, u.z * u.y + u.x, u.z * u.z⟩

/-- The fold rule: crossing from the face with outward normal `n` to the adjacent face with
outward normal `m` turns the frame by the quarter turn about the fold line `n × m`. -/
def foldTurn (n m : V3) : M3 := quarter (cross n m)

/-- The six outward face normals of the cube. -/
def normals : List V3 := [ex, ey, ez, neg ex, neg ey, neg ez]

/-- The six quarter turns about the coordinate lines. -/
def foldTurns : List M3 := [qx, qy, qz, qxInv, transpose qy, qzInv]

/-- For any two adjacent faces (perpendicular normals), the fold rule gives a frame map that
takes the first normal to the second, crossing back gives its transpose, and it is one of the
six quarter turns. On the faces `x = 1 → y = 1 → z = 1` it gives `qz`, `qx`, `qy`. -/
theorem fold_rule :
    (∀ n ∈ normals, ∀ m ∈ normals, dot n m = 0 →
      IsTurn (foldTurn n m) ∧ act (foldTurn n m) n = m ∧
        foldTurn m n = transpose (foldTurn n m) ∧ Among (foldTurn n m) foldTurns) ∧
      foldTurn ex ey = qz ∧ foldTurn ey ez = qx ∧ foldTurn ez ex = qy := by decide

/-- The frame carried around a corner, crossing from the face with normal `a` to `b`, from `b`
to `c`, and from `c` back to `a`. -/
def loop3 (a b c : V3) : M3 := mul (foldTurn c a) (mul (foldTurn b c) (foldTurn a b))

/-- `orient a b c = 1`: the loop `a → b → c → a` runs counterclockwise seen from outside the
corner `a + b + c`; `orient a b c = −1`: clockwise. -/
def orient (a b c : V3) : Int := dot (cross a b) c

/-- Counterclockwise seen from outside, the loop around each of the four corners of the face
`x = 1`, started on that face, gives `qx`, the quarter turn about `e_x` in the positive sense;
`cornerHol` is the loop at `(1, 1, 1)`. -/
theorem ccw_corner_loops_on_face :
    orient ex ey ez = 1 ∧ orient ex (neg ey) (neg ez) = 1 ∧ orient ex ez (neg ey) = 1 ∧
      orient ex (neg ez) ey = 1 ∧ cornerHol = loop3 ex ey ez ∧
      loop3 ex ey ez = qx ∧ loop3 ex (neg ey) (neg ez) = qx ∧
      loop3 ex ez (neg ey) = qx ∧ loop3 ex (neg ez) ey = qx := by decide

/-- At every corner of the cube and from each of its three faces, the counterclockwise loop
(seen from outside) gives the positive quarter turn about the starting face's normal, and the
clockwise loop its transpose. -/
theorem every_corner_loop :
    ∀ a ∈ normals, ∀ b ∈ normals, ∀ c ∈ normals, dot a b = 0 → dot b c = 0 → dot c a = 0 →
      (orient a b c = 1 → loop3 a b c = quarter a) ∧
        (orient a b c = -1 → loop3 a b c = transpose (quarter a)) := by decide

/-- The loop around the corner `(1, −1, 1)` the other way, clockwise seen from outside:
faces `x = 1 → y = −1 → z = 1 → x = 1`. -/
def cornerHol' : M3 := mul qy (mul qxInv qzInv)

/-- The same corner traversed the other way (clockwise) gives the inverse turn `qx³`, the
transpose of `qx`; it is not `qx`. -/
theorem clockwise_loop_inverse :
    orient ex (neg ey) ez = -1 ∧ cornerHol' = loop3 ex (neg ey) ez ∧
      IsTurn cornerHol' ∧ act cornerHol' ex = ex ∧
      cornerHol' = transpose (loop3 ex ez (neg ey)) ∧ cornerHol' = transpose cornerHol ∧
      mul cornerHol cornerHol' = one ∧ cornerHol' ≠ cornerHol := by decide

/-! ## Holonomies based on one face -/

/-- The 24 frame maps that permute the coordinate axes with signs. -/
def cubeTurns : List M3 :=
  [⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, -1, 0, 0, 0, -1⟩, ⟨-1, 0, 0, 0, 1, 0, 0, 0, -1⟩,
   ⟨-1, 0, 0, 0, -1, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 1, 0, -1, 0⟩, ⟨1, 0, 0, 0, 0, -1, 0, 1, 0⟩,
   ⟨-1, 0, 0, 0, 0, 1, 0, 1, 0⟩, ⟨-1, 0, 0, 0, 0, -1, 0, -1, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0, 0, -1⟩,
   ⟨0, 1, 0, -1, 0, 0, 0, 0, 1⟩, ⟨0, -1, 0, 1, 0, 0, 0, 0, 1⟩, ⟨0, -1, 0, -1, 0, 0, 0, 0, -1⟩,
   ⟨0, 1, 0, 0, 0, 1, 1, 0, 0⟩, ⟨0, 1, 0, 0, 0, -1, -1, 0, 0⟩, ⟨0, -1, 0, 0, 0, 1, -1, 0, 0⟩,
   ⟨0, -1, 0, 0, 0, -1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0, 1, 0⟩, ⟨0, 0, 1, -1, 0, 0, 0, -1, 0⟩,
   ⟨0, 0, -1, 1, 0, 0, 0, -1, 0⟩, ⟨0, 0, -1, -1, 0, 0, 0, 1, 0⟩, ⟨0, 0, 1, 0, 1, 0, -1, 0, 0⟩,
   ⟨0, 0, 1, 0, -1, 0, 1, 0, 0⟩, ⟨0, 0, -1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, -1, 0, -1, 0, -1, 0, 0⟩]

/-- The four turns about the `x` line: the powers of `qx`. -/
def xTurns : List M3 := [one, qx, mul qx qx, mul qx (mul qx qx)]

/-- The product of a list of turns, the first applied last. -/
def word : List M3 → M3
  | [] => one
  | F :: w => mul F (word w)

/-- The 24 maps are pairwise distinct frame maps, contain `1`, and are closed under the six
quarter turns. -/
theorem cubeTurns_closed :
    cubeTurns.length = 24 ∧ Distinct cubeTurns ∧ Among one cubeTurns ∧
      (∀ A ∈ cubeTurns, IsTurn A) ∧ ∀ F ∈ foldTurns, ∀ A ∈ cubeTurns, Among (mul F A) cubeTurns := by decide

/-- Among the 24, the maps fixing `e_x` are exactly the four powers of `qx`. -/
theorem face_stabiliser :
    (∀ A ∈ cubeTurns, act A ex = ex → Among A xTurns) ∧
      ∀ A ∈ xTurns, Among A cubeTurns ∧ act A ex = ex := by decide

/-- The four powers of `qx` commute. -/
theorem xTurns_commute : ∀ A ∈ xTurns, ∀ B ∈ xTurns, mul A B = mul B A := by decide

/-- Every product of the six quarter turns is one of the 24. -/
theorem word_mem_cubeTurns (w : List M3) (h : ∀ F ∈ w, F ∈ foldTurns) : word w ∈ cubeTurns := by
  induction w with
  | nil => exact among_mem cubeTurns_closed.2.2.1
  | cons F w ih =>
    exact among_mem (cubeTurns_closed.2.2.2.2 F (h F (List.Mem.head w)) (word w)
      (ih fun G hG => h G (List.Mem.tail F hG)))

/-- A product of the six quarter turns that fixes `e_x` is a power of `qx`. -/
theorem fixing_ex_is_x_turn (w : List M3) (h : ∀ F ∈ w, F ∈ foldTurns)
    (hfix : act (word w) ex = ex) : word w ∈ xTurns :=
  among_mem (face_stabiliser.1 _ (word_mem_cubeTurns w h) hfix)

/-- Two products of the six quarter turns that both fix `e_x` commute. -/
theorem face_holonomies_commute (w w' : List M3) (h : ∀ F ∈ w, F ∈ foldTurns)
    (h' : ∀ F ∈ w', F ∈ foldTurns) (hf : act (word w) ex = ex) (hf' : act (word w') ex = ex) :
    mul (word w) (word w') = mul (word w') (word w) :=
  xTurns_commute _ (fixing_ex_is_x_turn w h hf) _ (fixing_ex_is_x_turn w' h' hf')

/-- The two corner loops are products of the six quarter turns: `qx` and its third power. -/
theorem corner_words :
    cornerHol = word [qy, qx, qz] ∧ cornerHol' = word [qy, qxInv, qzInv] ∧
      cornerHol = qx ∧ cornerHol' = mul qx (mul qx qx) := by decide

/-! ## Hinges along different lines -/

/-- Two quarter-turn hinges along different lines do not commute, and the product of the two
hinge turns sends no coordinate axis to itself or to its negative. -/
theorem hinges_do_not_commute :
    mul qz qx ≠ mul qx qz ∧
      act (mul qx qz) ex ≠ ex ∧ act (mul qx qz) ey ≠ ey ∧ act (mul qx qz) ez ≠ ez ∧
      act (mul qx qz) ex ≠ neg ex ∧ act (mul qx qz) ey ≠ neg ey ∧
      act (mul qx qz) ez ≠ neg ez := by decide

/-- The product of the two hinge turns is a turn of order three about the diagonal
`(1, −1, 1)`: an axis that neither hinge line supplies. -/
theorem two_hinge_product_axis :
    IsTurn (mul qx qz) ∧ act (mul qx qz) ⟨1, -1, 1⟩ = ⟨1, -1, 1⟩ ∧
      mul qx qz ≠ one ∧ mul (mul qx qz) (mul qx qz) ≠ one ∧
      mul (mul qx qz) (mul (mul qx qz) (mul qx qz)) = one := by decide

/-! ## Turn count over the cube -/

/-- Quarter-turn deficit of a vertex with `k` squares: `4 − k`. -/
def deficit (k : Int) : Int := 4 - k

/-- Plain cube: eight corners of three squares. 2×2 subdivision: eight corners of three, twelve
fold midpoints and six face centres of four. Both sums are `4 χ` with `χ = 2`. -/
theorem cube_turn_count :
    8 * deficit 3 = 4 * ((8 : Int) - 12 + 6) ∧
      8 * deficit 3 + 12 * deficit 4 + 6 * deficit 4 = 4 * ((26 : Int) - 48 + 24) := by decide

/-- The corner holonomy, loop taken counterclockwise seen from outside, is the quarter turn
`qx` about the face normal, positive sense (`e_y ↦ e_z`), and the corner's deficit is one
quarter turn; a fold point has deficit zero and the out-and-back fold crossing composes to
one. -/
theorem deficit_as_turn :
    orient ex ey ez = 1 ∧
      deficit 3 = 1 ∧ cornerHol = qx ∧ act cornerHol ey = ez ∧
      deficit 4 = 0 ∧ mul qzInv qz = one := by decide

end WitnessedDifference.CornerHolonomy

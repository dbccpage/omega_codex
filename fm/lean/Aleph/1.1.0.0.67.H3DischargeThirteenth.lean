/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeThirteenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Thirteenth discharge: ninth-state quotient on two multiplicity states

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Source read: `lean4/Thirteenth/Rename.lean` (`coarse_swap`).
The finite readings stay on the earlier carrier. This file is the quotient home.

Task: name one canonical writing of `0 r 1` and `0 s 1` after the coarser sum.
Comparison class: two-term multiplicity states, quotiented by the sum of the two
relations and by the swap of the two terms.
Cost measure: the coarser sum at each ordered pair.

`rSide` is multiplicity 1 with `r` at `(0, 1)` and 0 with `s`.
`sSide` exchanges the relations. The cells are `(0,0), (0,1), (1,0), (1,1)`.
The canonical writing is the lesser of the summed table and the table after
swapping the two terms. Both states meet at `⟨0, 0, 1, 0⟩`.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeThirteenth

structure Cell4 where
  c00 : Nat
  c01 : Nat
  c10 : Nat
  c11 : Nat
  deriving DecidableEq, Repr

structure MulState where
  r : Cell4
  s : Cell4
  deriving DecidableEq, Repr

def coarse (m : MulState) : Cell4 :=
  ⟨m.r.c00 + m.s.c00, m.r.c01 + m.s.c01, m.r.c10 + m.s.c10, m.r.c11 + m.s.c11⟩

def exchange (m : MulState) : MulState :=
  ⟨m.s, m.r⟩

/-- Swap the two terms. Pair `(x, y)` moves to `(1 - x, 1 - y)`. -/
def Cell4.swapTerms (c : Cell4) : Cell4 :=
  ⟨c.c11, c.c10, c.c01, c.c00⟩

/-- Lesser table in cell order `(0,0)`, `(0,1)`, `(1,0)`, `(1,1)`. -/
def Cell4.prefers (a b : Cell4) : Bool :=
  if a.c00 < b.c00 then true
  else if b.c00 < a.c00 then false
  else if a.c01 < b.c01 then true
  else if b.c01 < a.c01 then false
  else if a.c10 < b.c10 then true
  else if b.c10 < a.c10 then false
  else decide (a.c11 ≤ b.c11)

def Cell4.canonical (c : Cell4) : Cell4 :=
  let swapped := c.swapTerms
  if c.prefers swapped then c else swapped

/-- Canonical writing of the ninth-state quotient: least term-swap of the coarser sum. -/
def canonicalNinth (m : MulState) : Cell4 :=
  (coarse m).canonical

def rSide : MulState :=
  ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

def sSide : MulState :=
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩⟩

theorem Cell4.ext {a b : Cell4}
    (h00 : a.c00 = b.c00) (h01 : a.c01 = b.c01)
    (h10 : a.c10 = b.c10) (h11 : a.c11 = b.c11) : a = b := by
  cases a with
  | mk a00 a01 a10 a11 =>
    cases b with
    | mk b00 b01 b10 b11 =>
      subst h00
      subst h01
      subst h10
      subst h11
      rfl

theorem coarse_swap (m : MulState) : coarse (exchange m) = coarse m := by
  cases m with
  | mk r s =>
    cases r with
    | mk r00 r01 r10 r11 =>
      cases s with
      | mk s00 s01 s10 s11 =>
        apply Cell4.ext
        · exact Nat.add_comm s00 r00
        · exact Nat.add_comm s01 r01
        · exact Nat.add_comm s10 r10
        · exact Nat.add_comm s11 r11

theorem quotient_pairs :
    rSide ≠ sSide ∧
      coarse rSide = coarse sSide ∧
      canonicalNinth rSide = canonicalNinth sSide ∧
      canonicalNinth rSide = ⟨0, 0, 1, 0⟩ ∧
      exchange rSide = sSide := by
  decide

end WitnessedDifference.H3DischargeThirteenth

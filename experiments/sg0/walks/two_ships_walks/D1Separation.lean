/-
# Two Ships D1: totals and reunion do not determine the intermediate comparison

Self-contained finite separation experiment (experiments/sg0/two_ships_d1).
Lean 4 core only, `import Init`, no sorry / admit / custom axioms, no Mathlib.

Declared terms (see spec.md in this directory):
- A voyage with a common departure event D, a common reunion event R, and
  one pair of intermediate events linked by an explicitly witnessed
  correspondence E. The model uses that correspondence as a declared term.
- A reconstruction is a leg-split tick count `(a1, a2, b1, b2) : Nat^4`:
  ship A reads `a1` ticks on leg D->E and `a2` on leg E->R; ship B likewise.
  The declared class is ALL such splits (no constant-rate term).
- Report `p = (a1+a2, b1+b2, (a1+a2)-(b1+b2) : Nat x Nat x Int)`:
  the two totals and the reunion difference.
- Demand `d = delta1 = (a1 : Int) - b1`: which clock was ahead at E, and by
  how much.

Pattern: this extends to D1 (event correspondence + scalar clock transport)
the checked finite separation pattern already established in ANA-200 at D2 by
OP-07 (one bearing separates inertial from twirled at equal scalar record;
ledger section 14.2, CLOSED ON FINITE WITNESS) and at the joint
transport-and-phase level by OP-10 (one-loop joint record separates metric
from fixed flat and flat+drift, not from adjustable flat transport; CLOSED ON
DISCRETE KINEMATIC MODEL). No novelty is claimed over OP-07 / OP-10.

The definitions `Obstructed` / `FactorsThrough` are stated locally in the
style of the Aleph obstruction calculus. The experiment is standalone.
Integration with the consolidation from PR #1979 and registration in the
ANA-200 ledger are follow-up work.

What this file establishes is underdetermination inside the declared class
only. It establishes nothing about curvature, GR, QM, or nature.
AuthorityEffect: None.
-/

namespace TwoShipsD1

/-- A reconstruction: leg-split tick counts for the two ships. -/
structure Split where
  a1 : Nat
  a2 : Nat
  b1 : Nat
  b2 : Nat
deriving DecidableEq, Repr

/-- Total ticks read by ship A over the whole voyage. -/
def totA (s : Split) : Nat := s.a1 + s.a2

/-- Total ticks read by ship B over the whole voyage. -/
def totB (s : Split) : Nat := s.b1 + s.b2

/-- The report: both totals and the reunion difference. -/
def report (s : Split) : Nat × Nat × Int :=
  (totA s, totB s, (totA s : Int) - (totB s : Int))

/-- The demand: the leg-1 clock difference at the intermediate event E. -/
def demand (s : Split) : Int := (s.a1 : Int) - (s.b1 : Int)

/-- The refined report adds the leg-1 difference. The two counts at E
suffice to compute this difference. -/
def refined (s : Split) : (Nat × Nat × Int) × Int := (report s, demand s)

/-- Sign of an integer, as -1 / 0 / +1. -/
def sign (n : Int) : Int := if 0 < n then 1 else if n < 0 then -1 else 0

/-- `d` is obstructed at report `p`: two reconstructions agree on the
report and disagree on the demand. -/
def Obstructed {α β : Type} (p : Split → α) (d : Split → β) : Prop :=
  ∃ x y, p x = p y ∧ d x ≠ d y

/-- `d` factors through `p`: some function of the report returns the demand
on every reconstruction. -/
def FactorsThrough {α β : Type} (p : Split → α) (d : Split → β) : Prop :=
  ∃ f : α → β, ∀ z, d z = f (p z)

/-- First witness: leg profiles (6,4) against (3,5). -/
def witX : Split := ⟨6, 4, 3, 5⟩

/-- Second witness: leg profiles (4,6) against (5,3). -/
def witY : Split := ⟨4, 6, 5, 3⟩

/-- Third split, used in the sign and one-bit insufficiency proofs:
same totals as `witX`, same sign of the leg-1 difference, different value. -/
def witZ : Split := ⟨5, 5, 3, 5⟩

/-- The two witnesses have identical reports: totals (10, 8), reunion +2. -/
theorem pair_report_eq : report witX = report witY := by decide

/-- Their leg-1 differences disagree: +3 against -1. -/
theorem pair_demand_ne : demand witX ≠ demand witY := by decide

/-- The obstruction, witnessed: totals and reunion difference do not
determine the intermediate comparison at E. -/
theorem obstructed : Obstructed report demand :=
  ⟨witX, witY, pair_report_eq, pair_demand_ne⟩

/-- General theorem (not just the pair): the demand does not factor through
the report on the declared class. -/
theorem no_factorization : ¬ FactorsThrough report demand := by
  rintro ⟨f, hf⟩
  apply pair_demand_ne
  rw [hf witX, hf witY, pair_report_eq]

/-- The separating lift works: the demand descends through the refined
report, because it is a projection of it. -/
theorem refined_descent : FactorsThrough refined demand :=
  ⟨fun r => r.2, fun _ => rfl⟩

/-- The sign of the leg-1 difference distinguishes the two witnesses. -/
theorem sign_separates_pair : sign (demand witX) ≠ sign (demand witY) := by
  decide

/-- The Boolean test for a positive difference distinguishes this pair. -/
theorem positive_bit_separates_pair :
    decide (0 < demand witX) ≠ decide (0 < demand witY) := by
  decide

/-- The three-valued sign fails to determine the demand:
`witX` and `witZ` share the report and the sign (+1) yet their leg-1
differences are +3 and +2. -/
theorem sign_does_not_determine_demand :
    ∃ u v, report u = report v ∧ sign (demand u) = sign (demand v) ∧
      demand u ≠ demand v :=
  ⟨witX, witZ, by decide, by decide, by decide⟩

/-- No Boolean supplement lets the report recover the demand on all splits.
Three splits share a report and have pairwise distinct demands. -/
theorem no_one_bit_factorization (bit : Split → Bool) :
    ¬ FactorsThrough (fun s => (report s, bit s)) demand := by
  rintro ⟨decode, h⟩
  have separates (u v : Split) (same_report : report u = report v)
      (different_demand : demand u ≠ demand v) : bit u ≠ bit v := by
    intro same_bit
    apply different_demand
    rw [h u, h v]
    change decode (report u, bit u) = decode (report v, bit v)
    rw [same_report, same_bit]
  have xy := separates witX witY pair_report_eq pair_demand_ne
  have xz := separates witX witZ (by decide) (by decide)
  have yz := separates witY witZ (by decide) (by decide)
  cases hx : bit witX <;> cases hy : bit witY <;> cases hz : bit witZ <;>
    first
    | exact xy (hx.trans hy.symm)
    | exact xz (hx.trans hz.symm)
    | exact yz (hy.trans hz.symm)

/-- Negative control, in theorem form: under the equal-split restriction
(each ship splits its own total equally between the two legs), the leg-1
difference IS determined by the report -- indeed by the reunion difference
alone, via `2 * delta1 = totA - totB`. The obstruction above therefore
depends on the declared class being unrestricted; it is not an artifact
that survives every restriction. -/
theorem equal_split_determines (s : Split) (hA : s.a2 = s.a1) (hB : s.b2 = s.b1) :
    2 * demand s = (totA s : Int) - (totB s : Int) := by
  unfold demand totA totB
  omega

end TwoShipsD1

-- Axiom audit (output recorded in receipt.md)
#print axioms TwoShipsD1.obstructed
#print axioms TwoShipsD1.no_factorization
#print axioms TwoShipsD1.refined_descent
#print axioms TwoShipsD1.sign_separates_pair
#print axioms TwoShipsD1.positive_bit_separates_pair
#print axioms TwoShipsD1.sign_does_not_determine_demand
#print axioms TwoShipsD1.no_one_bit_factorization
#print axioms TwoShipsD1.equal_split_determines

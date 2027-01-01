# Two Ships D1 experiment: event correspondence and scalar clock transport

**Status:** CHECKED FINITE EXAMPLE (Lean, core-only) + exact Python enumeration.
**AuthorityEffect: None.**
**Base:** main `14c505117b2dca90d0a93d1db5bf27001d349128` (re-pinned 2027-01-01).
**Home:** `experiments/sg0/two_ships_d1/` — new files only. Integration into
ANA-200 / Aleph is a follow-up owed after PR #1979 lands (see receipt.md).

## Question

What additional distinction must be witnessed before the two ships' record
determines how their clocks compared at an intermediate event — not merely
at departure and reunion?

This is demand **D1** (event correspondence + scalar clock transport) in the
ANA-200 D0–D6 ladder. D0 (elapsed counts and reunion comparison alone) is
already known insufficient: TS-V-05 (elapsed-tick cochain has nonzero period,
PROVED) and TS-V-10 (the whole joint record of §7 has one flat realization,
NOT DERIVED) — cited here, not re-claimed.

## Declared terms

- A voyage with a **common departure event D** and a **common reunion
  event R**, and **one intermediate event E** whose correspondence between
  the two ships is *explicitly witnessed*: both ships are present at E / a
  signal is exchanged at E. This correspondence is a declared term of the
  experiment. No event identification is smuggled in beyond D, E, R as
  declared.
- A **reconstruction** is a leg-split tick count
  `(a1, a2, b1, b2) : ℕ⁴`: ship A reads `a1` ticks on leg D→E and `a2` on
  leg E→R; ship B reads `b1`, `b2` likewise.
- **Declared class:** *all* such splits. No constant-rate term, no
  equal-split discipline, no ambient clock, no privileged observer, no
  ambient geometry.
- **Report** `p = (a1+a2, b1+b2, (a1+a2) − (b1+b2))`: the two totals and
  the reunion difference — everything the D0 record carries about this
  voyage, plus the fact that E is a common event (the splits are over the
  *same* two legs for both ships).
- **Demand** `d = δ1 = a1 − b1 ∈ ℤ`: which clock was ahead at E, and by
  how much.

## Result (checked finite example + one general theorem)

Witness pair:

| split | (a1,a2) | (b1,b2) | totals | reunion | δ1 |
|---|---|---|---|---|---|
| x | (6,4) | (3,5) | (10,8) | +2 | **+3** |
| y | (4,6) | (5,3) | (10,8) | +2 | **−1** |

`p(x) = p(y)` and `d(x) ≠ d(y)`: the totals and the reunion comparison do
**not** determine the intermediate comparison at E, even with the event
correspondence at E declared. (`TwoShipsD1.obstructed`, by `decide`.)

General form (`TwoShipsD1.no_factorization`): on the declared class the
demand does not factor through the report — there is no function `f` with
`d(z) = f(p(z))` for all splits `z`. This is proved from the pair, so it is
a theorem about the declared class, not an enumeration summary.

Enumeration (Python, exact integers, `check_d1.py`): at totals (10, 8)
there are exactly **99 splits** (11 × 9), the single report `(10, 8, +2)`
is carried by all of them, and δ1 attains **every integer in [−8, 10]**
(19 values). The report therefore carries no information at all about δ1
at these totals beyond the class itself.

### Interpretations (labelled as interpretations, not established physics)

- x can be read as asymmetric leg profiles with no transport defect:
  A simply ran fast before E and slow after; B the reverse.
- y can be read as a different leg-1 relation whose difference is absorbed
  on leg 2 — a scalar clock-transport-defect reading.

The mathematics establishes only that the *record* cannot distinguish
readings of this kind within the declared class. It does not establish
that either reading is realized by any physical protocol.

## The separating lift, and its exact minimality

Refined report `p* = (p, δ1)` — equivalently, witnessing both ships' tick
counts *at E*, not only at reunion. The demand descends through `p*`
because it is a projection of it (`TwoShipsD1.refined_descent`).

Minimality, stated precisely:

1. **Zero added comparisons cannot separate x and y** — that is the
   obstruction itself.
2. **For this pair, one bit suffices:** sign(δ1) is +1 for x and −1 for y
   (`TwoShipsD1.sign_separates_pair`).
3. **One bit does not suffice over the whole declared class:** z = (5,5,3,5)
   has the same report (10,8,+2) and the same sign (+1) as x, but δ1 = +2
   ≠ +3 (`TwoShipsD1.sign_does_not_determine_demand`). Determining the
   demand over the class requires the integer δ1 itself, i.e. the actual
   leg-1 counts at E.

## Negative control (ran, passed)

Under the **equal-split restriction** — each ship splits its own total
equally between the legs (`a2 = a1`, `b2 = b1`) — the obstruction
disappears: `2·δ1 = totA − totB`, so δ1 is determined by the reunion
difference alone. Lean: `TwoShipsD1.equal_split_determines` (general
theorem). Python: verified without exception over all 121 restricted
splits with totals ≤ 20; at totals (10, 8) the restricted class is the
single split (5,5,4,4) with δ1 = +1. The obstruction therefore depends on
the declared class being unrestricted; it is a statement about what the
*record* determines, not a law about clocks.

## Relation to established results (pattern followed, nothing re-claimed)

- **OP-07** (ANA-200 ledger §14.2, CLOSED ON FINITE WITNESS): a single
  bearing at `t = t_*` distinguishes inertial `(0,1,0)` from twirled
  `(sin θ, 0, cos θ)` sharing identical `(r, tau, F_12, F_21)` — a checked
  finite separation witness at **D2** (bearing / oriented frame). This
  experiment is the same pattern one level down, at **D1**: the missing
  distinction is a scalar (the leg-1 tick counts at E), not a bearing.
- **OP-10** (ledger §14.2, CLOSED ON DISCRETE KINEMATIC MODEL): the
  one-loop joint record `(K_ab, Δφ)` separates metric `(Rot90, π/4)` from
  fixed flat `(I, 0)` and flat+drift `(I, π/4)`, but not from adjustable
  flat transport — joint transport-and-phase separation against
  *restricted* flat rivals. The present result is complementary and
  weaker in kind: against the *unrestricted* split class, even the scalar
  intermediate comparison is undetermined; and, in the same spirit as
  OP-10's adjustable-transport limit, the equal-split control shows the
  obstruction vanishes once the class is restricted.
- **TS-C-05 ≠ TS-C-07** (ledger §14.7): TS-C-05 is the classical-feedback
  rival (separable states give `S ≤ √2` with trusted analyzers; feedback
  attains it and matches the aging sign and quarter-turn score, PROVED).
  TS-C-07 is the fixed-background entangling circuit (same state on every
  protocol tested, CHECKED). They are different rivals and are not
  conflated anywhere in this experiment; neither is used here, since D1
  concerns the clock record, not the Bell scores.

## What is NOT established

- No curvature, no GR, no QM, no unification — nothing about nature.
- No claim that any physical protocol realizes x or y; the splits are
  reconstructions inside the declared class.
- No exhaustiveness claim for any rule set; no new primitive.
- The result is about the declared finite class. Adding terms (a rate
  discipline, a transport law, a bearing, a phase record) changes the
  class and may remove the obstruction — the equal-split control is one
  exhibited instance of exactly that.

## Files

- `D1Separation.lean` — the Lean results above, self-contained, core-only.
- `check_d1.py` — exact integer enumeration and controls (exit 0).
- `receipt.md` — commands, exit codes, axioms, hashes, fences.

# Two Ships D1 experiment: event correspondence and scalar clock transport

**Status:** CHECKED FINITE EXAMPLE (Lean, core-only) + exact Python enumeration.
**AuthorityEffect: None.**
**Base:** main `14c505117b2dca90d0a93d1db5bf27001d349128` (re-pinned 2027-01-01).
**Home:** `experiments/sg0/two_ships_d1/`. Integration with the Aleph
consolidation from PR #1979 and registration in ANA-200 are follow-up work.

## Question

What additional distinction must be witnessed before the two ships' record
determines how their clocks compared at an intermediate event — not merely
at departure and reunion?

This is demand **D1** (event correspondence + scalar clock transport) in the
ANA-200 D0–D6 ladder. Related ledger rows cover the nonzero elapsed-tick
cochain period (TS-V-05) and the flat realization of the joint record
(TS-V-10). This experiment asks what the elapsed counts and reunion
comparison determine once the intermediate correspondence is supplied.

## Declared terms

- A voyage with a **common departure event D**, a **common reunion event R**
  and **one intermediate correspondence E**. The correspondence pairs one
  event on each ship and is supplied as a witnessed term. A shared event
  is the special case where both entries of the pair refer to that event.
- A **reconstruction** is a leg-split tick count
  `(a1, a2, b1, b2) : ℕ⁴`: ship A reads `a1` ticks on leg D→E and `a2` on
  leg E→R; ship B reads `b1`, `b2` likewise.
- **Declared class:** *all* such splits. No constant-rate term, no
  equal-split discipline, no ambient clock, no privileged observer, no
  ambient geometry.
- **Report** `p = (a1+a2, b1+b2, (a1+a2) − (b1+b2))`: the two totals and
  the reunion difference. The correspondence E is held fixed across all
  reconstructions.
- **Demand** `d = δ1 = a1 − b1 ∈ ℤ`: which clock was ahead at E, and by
  how much.

## Obstruction from a finite witness

Witness pair:

| split | (a1,a2) | (b1,b2) | totals | reunion | δ1 |
| --- | --- | --- | --- | --- | --- |
| x | (6,4) | (3,5) | (10,8) | +2 | **+3** |
| y | (4,6) | (5,3) | (10,8) | +2 | **−1** |

`p(x) = p(y)` and `d(x) ≠ d(y)`: the totals and the reunion comparison do
**not** determine the intermediate comparison at E, even with the event
correspondence at E declared. `TwoShipsD1.obstructed` uses the two splits
and the decidable checks of their reports and demands.

General form (`TwoShipsD1.no_factorization`): on the declared class the
demand does not factor through the report — there is no function `f` with
`d(z) = f(p(z))` for all splits `z`. This is proved from the pair, so it is
a theorem about the declared class, not an enumeration summary.

Enumeration (Python, exact integers, `check_d1.py`): at totals (10, 8)
there are exactly **99 splits** (11 × 9), the single report `(10, 8, +2)`
is carried by all of them, and δ1 attains **every integer in [−8, 10]**
(19 values). The report therefore carries no information at all about δ1
at these totals beyond the class itself.

### Interpretations

- x can be read as asymmetric leg profiles after supplying leg durations.
- y can be read as a different leg-1 relation whose difference is absorbed
  on leg 2 — a scalar clock-transport-defect reading.

The mathematics establishes only that the *record* cannot distinguish
readings of this kind within the declared class. It does not establish
that either reading is realized by any physical protocol.

## The separating lift and its information bounds

The refined report `p* = (p, δ1)` recovers the demand by projection
(`TwoShipsD1.refined_descent`). Witnessing both leg-1 counts supplies
`δ1` by subtraction. The difference alone can leave those counts
underdetermined.

Minimality, stated precisely:

1. **Zero added comparisons cannot separate x and y** — that is the
   obstruction itself.
2. **For this pair, one bit suffices.** The Boolean test `δ1 > 0` is true
   for x and false for y (`TwoShipsD1.positive_bit_separates_pair`).
3. **Every one-bit supplement fails on the whole declared class.** With
   z = (5,5,3,5), the three splits have one report (10,8,+2) and three
   distinct demands (+3, −1, +2). Any function from splits to Booleans
   assigns the same bit to two of these splits, so the original report and
   the bit cannot recover both demands (`TwoShipsD1.no_one_bit_factorization`).
4. **The three-valued sign also fails to recover the difference.** x and z
   both have sign +1 (`TwoShipsD1.sign_does_not_determine_demand`).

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
- The result covers all splits in `ℕ⁴`. The witness set and the Python
  enumerations are finite. Adding terms (a rate
  discipline, a transport law, a bearing, a phase record) changes the
  class and may remove the obstruction — the equal-split control is one
  exhibited instance of exactly that.

## Files

- `D1Separation.lean` — the Lean results above, self-contained, core-only.
- `check_d1.py` — exact integer enumeration and controls (exit 0).
- `receipt.md` — commands, exit codes, axioms, hashes, fences.

# Receipt — Two Ships D1 experiment

**Date:** 2027-01-01. **Base (re-pinned immediately before branching):**
main `14c505117b2dca90d0a93d1db5bf27001d349128`.
**Branch:** `arlo/two-ships-d1-experiment`. **AuthorityEffect: None.**

## Prior-art verification (read at the pinned base before writing)

In `atlas/ANA-200-SR-GR/paper_claim_ledger.md` at the base SHA:

- **OP-07** (§14.2): "Single bearing at `t = t_*` distinguishes inertial
  `(0,1,0)` from twirled `(sin θ, 0, cos θ)` sharing identical
  `(r, tau, F_12, F_21)`" — CLOSED ON FINITE WITNESS. A checked finite
  bearing-separation witness (D2) already exists; this experiment claims
  no novelty over it and follows its pattern at D1.
- **OP-10** (§14.2): "One-loop joint record `(K_ab, Δφ)` separates metric
  `(Rot90, π/4)` from fixed flat `(I, 0)` and flat+drift `(I, π/4)`, not
  from adjustable flat transport" — CLOSED ON DISCRETE KINEMATIC MODEL.
  Joint transport-and-phase separation against restricted flat rivals
  already exists; not re-claimed.
- **TS-C-05** (§14.7): separable states give `S ≤ √2` with trusted
  analyzers; classical feedback attains it — PROVED. **TS-C-07** (§14.7):
  a fixed-background entangling circuit gives the same state on every
  protocol tested — CHECKED. Distinct rows, not conflated.
- **TS-V-05** (§14.6): elapsed-tick cochain period `−(k−1)²j`, not exact —
  PROVED. **TS-V-10** (§14.6): within the §7 terms the whole joint record
  has one flat realization — NOT DERIVED. These rows give the prior
  context for the D1 experiment.

## Original verification at `6a05882524ecd9982598cb2823e4959c8c23042d`

Lean (pinned toolchain, standalone file check):

``` text
~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean D1Separation.lean
exit 0
```

`#print axioms` output, verbatim:

```text
'TwoShipsD1.obstructed' does not depend on any axioms
'TwoShipsD1.no_factorization' does not depend on any axioms
'TwoShipsD1.refined_descent' does not depend on any axioms
'TwoShipsD1.sign_separates_pair' does not depend on any axioms
'TwoShipsD1.sign_does_not_determine_demand' does not depend on any axioms
'TwoShipsD1.equal_split_determines' depends on axioms: [propext, Quot.sound]
```

No sorry, no admit, no custom axioms; `import Init` only; no Mathlib.
(`equal_split_determines` uses `omega`; its axiom set is the standard
core pair, no `Classical.choice`, no `Lean.ofReduceBool` — no
`native_decide` is used anywhere.)

Python (exact integers only, no floats):

```text
python3 check_d1.py
exit 0   (10/10 checks PASS)
```

Enumeration results as actually computed: **99 splits** at totals
(10, 8); δ1 attains **every integer in [−8, 10]** (19 values) at the
single report (10, 8, +2); witness pair p(x)=p(y)=(10,8,+2), δ1(x)=+3,
δ1(y)=−1; sign separates the pair (+1/−1); counterexample z=(5,5,3,5)
shares report and sign with x at δ1=+2; negative control — equal-split
restriction `a2=a1 ∧ b2=b1`: `2·δ1 = A − B` holds for all **121**
restricted splits with totals ≤ 20, and the restricted class at totals
(10, 8) is exactly `[(5,5,4,4)]` with δ1=+1.

## Original file hashes (SHA-256)

```text
3f02edae02641d37967bc6299fb1b9b3c78fd221d5d3a6a975a43b309a28c4d5  spec.md
81622aa42aa324067ed8d8075dd52bbb836a1b32a445c16a5e76c9fa58fe88a3  D1Separation.lean
442e0dac924032797f18d02e459359d9b638b3cbc007db11c951781037a4e1e3  check_d1.py
```

## Review verification

The repair states the exact comparison class in Lean. The Boolean test
`δ1 > 0` separates x and y. The three splits x, y and z witness that
`δ1` cannot factor through the report augmented by any Boolean-valued
function on splits. The original sign counterexample remains distinct.

From this directory, the standalone Lean 4.35.0 command
`lean D1Separation.lean` and `python3 -I check_d1.py` both exited 0. The
Python checker passed all 12 checks, including every Boolean assignment
on the three witnesses. The new theorems
`TwoShipsD1.positive_bit_separates_pair` and
`TwoShipsD1.no_one_bit_factorization` have no axiom dependencies. In the
repeated audit, seven theorems showed no axiom dependencies.
`TwoShipsD1.equal_split_determines` reported `[propext, Quot.sound]`.

SHA-256 for the reviewed files:

```text
e4c9841a1482100769f19b52af4bdf1cf1ece88f081372864c18f74cd114105e  spec.md
d707a03dbaf26f4d13b3dbf7a42f2a90c6fbcf02871ae42c7df68fc0e82772a1  D1Separation.lean
f1ae66f6b4ac35c9b0c0381a6017b46138c16c2e3fd296af58419837e1687f12  check_d1.py
```

## Fences

- **Standalone Lean check only.** No `lake build` was run. The Lean file
  is self-contained and is **not** wired into `fm/lean/Aleph.lean`, any
  Aleph module, or the ANA-200 Monograph.
- **New files only**, all under `experiments/sg0/two_ships_d1/`. No path
  belonging to PR #1979 (open/unmerged at head `612b0f8f` at the time of
  this run, under repair in another chat) was touched.
- **Integration owed (follow-up to #1979):** wire
  `D1Separation` into the Aleph obstruction owner (or record it as
  subsumed by `TwoRulesConsolidation`), and register the D1 claim in
  `atlas/ANA-200-SR-GR/paper_claim_ledger.md` §14 alongside OP-07/OP-10.
  Until then this experiment stands as an experiment record, not a
  ledger claim.
- The mathematics establishes underdetermination within the declared
  class only: no curvature, no GR/QM, no claim about nature, no new
  primitive, no exhaustiveness claim. AuthorityEffect: None.

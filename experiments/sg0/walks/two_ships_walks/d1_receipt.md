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

```
~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean D1Separation.lean
exit 0
```

`#print axioms` output, verbatim:

```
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

```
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

```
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

```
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

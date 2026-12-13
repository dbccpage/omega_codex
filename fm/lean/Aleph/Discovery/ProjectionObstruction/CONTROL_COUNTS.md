# Control counts — fiber + width + six + covering + gauge + higher + mgauge + holonomy

## Follow-up verification after PR #1278 merge (2026-12-13)

PR #1278 merged at head `0a2ec23a` before this verification pass
landed; this follow-up is based on main `ad61f225`.  The merged
remediation already states C3/C4/C5 at object level
(`c3_not_best`, `c3_sign_witness`, `c4_sampled_estimate_not_bound`,
`c5_observable_cancellation`), bidirectional
`circulation_vs_curvature`, unique-decomposition
`splitting_control`, nonzero-leg hexagon doc, and corrected
`sharpJets_recurrence` annihilator `s(s-1)(s-2)`.  This pass adds
the quantified `identity_pairing_traceless` (PO-R1-03), the ledger
`formalization_scope` column, and the theorem-by-theorem fidelity
audit (`fidelity_audit.tsv`, 352 rows: 221 kernel-checked
statements, 38 arithmetic fixtures, 93 executable countermodels,
0 supplied-analytic-bridge theorems; ledger scope counts 76
supplied analytic bridge / 29 kernel-checked / 8 countermodel /
4 arithmetic fixture after reclassifying 9 overclaimed rows).

Verification (assembled import closure fetched from main; exact
main tree not claimed): all eight PO modules co-import and
`CertifiedHolonomy` compiles exit 0 under Lean 4.33.0 and 4.35.0;
axiom audit 352/352, identical footprints both toolchains, no
`sorryAx` (122 axiom-free, 153 propext/Quot-only, 77
Classical.choice); `lake build Aleph` exit 0 under pinned 4.33.0
(753 jobs, current `Aleph.lean` import surface incl. Pfp + Cogops
+ six PO modules); import-boundary checker exit 0 (658 Aleph
sources, 93 local dependencies, no forbidden imports).
Aggregate 4.35.0 is fenced: it fails outside Discovery at
`Aleph/0.3.1.0.0.MemoryRecall.lean` (`recall` token), unrelated to
these modules, which compile under 4.35.0 individually.
Controls: `controls_holonomy.py` 67,352 exact (E 67,336 / W 16);
prior suites unchanged.  No analytic claim is promoted;
AuthorityEffect: None.  Consolidation note only: CoveringDescent
residual cost, Pfp `Gluing`/`FiniteObstruction`, and
Phi(e)=inf attained iff exact realization are candidates for a
future common owner; no new owner is created here.


> **Historical (piece 8).** `controls_holonomy.py` **67,010**
> (E 66,997 / W 13 / S 0) exact int/Fraction: diagonal projector
> grid marginal/idempotent/kernel-iff, C3 exact example,
> triangle circ-iff-coboundary + stickiness brute-force value,
> hexagon/Lorentz/telescoping, diag(1,-1) cone grid. Prior
> suites re-run unchanged (6,330 + 172,646 + 28,029 + 147,542
> + 27,361 + 23,586 + 12,349).


> **Current (piece 7).** `controls_mgauge.py` **12,349**
> (E 12,336 / W 13 / S 0) exact int/Fraction: signed-perm iff
> over parametric families, spike diag-compat + monotonicity
> failure detection, Pythagorean triples scaled-rotation
> identity + l1/max failure detection, Prop7.1/Thm3.2
> algebra, k=1 boundary, S9b witnesses, halving scale-
> invariance. Prior suites re-run unchanged.
> **Current (piece 6).** `controls_higher.py` **23,586**
> (E 23,569 / W 16 / S 1) exact int/Fraction: triangle Hodge
> exhaustive, graded-square sign, projector algebra,
> retraction defect, recurrence onset exhaustive k<=3,
> sharpness, hockey-stick. Prior suites re-run unchanged.
> **Current (piece 5).** `controls_gauge.py` **27,361**
> (E 27,343 / W 18 / S 0) exact Int/Fraction: CE1-CE5 exhaustive
> small gauges + positive detection, swap identity over 6 projector
> samples x 625 matrices + non-idempotent failure witness, triangle/
> PhiQ diagonal lower bounds exhaustive, halving monotonicity,
> stochastic scaled contraction. Prior suites re-run unchanged:
> 6,330 + 172,646 + 28,029 + 147,542.

> **Current (piece 4).** `controls_covering.py` **147,542**
> (E 147,535 / W 6 / S 1) exact Int/Fraction: Thm3.2/Cor3.3
> exhaustive, flat coboundary iff vs brute section search,
> delta2K/delta2delta1/d2K, normal form/gauge, cokernel
> parity, weighted-max/LS Fraction grids, residual-6 witness.

> **Current (piece 3, 2026-12-13).** `controls_six.py` **28,029**
> passed (E 27,956 / W 73 / S 0): exhaustive 256 maps x 15 zero
> relations on BoolxBool (16 truth patterns; 3 implications hold,
> 27 refuted), Theorem 2 over 4 sections x 256 maps, Proposition 3
> over 15 partitions, named manuscript models with positive
> detection (defect model fires CD; identity clean). Prior suites
> unchanged: controls_fiber.py 6,330, controls_width.py 172,646.

> **Current (round 3, 2026-12-13).** `controls_fiber.py` 6,330
> passed (E 6,304 / W 25 / S 1; models 3,796, decoder comparisons
> 1,595). `controls_width.py` **172,646** passed (E 172,610 /
> W 35 / S 1; models 160,797, hypotheses satisfied 57,240 /
> rejected 69,768, decoder comparisons 6,937), including round-3
> occurrence-vs-distinct counting: multiplicity witnesses
> (occurrence 2/4/8 vs distinct 2/2/2 on the reviewer's lists)
> and exhaustive invariance/zero-detection over lists of length
> ≤ 4 on a 3-element carrier × all reports into 2 values × all
> demands into 3 values. Historical sections below preserved as
> written; superseded where they conflict (older totals 59,434 /
> 64,639, "staging only, not pushed").

AuthorityEffect: None. Exact int/Fraction only; no floats.
Remediation of PR #1274 review items 8–9 (staging only, not pushed).

## Commands run

```sh
cd ~/workspace/discovery_po/stage/fm/lean/Aleph/Discovery/ProjectionObstruction
python3 --version        # Python 3.12.3
python3 controls_fiber.py   # exit 0
python3 controls_width.py   # exit 0
```

Output:

```
exhaustive bridge cases=1537 joint cases=1641 coarsening pairs=288 monotonicity cases=80
Counter({'E': 6304, 'W': 25, 'S': 1})
TOTAL 6330 controls, all passed
receipt models_enumerated=3796
receipt hypotheses_satisfied=449
receipt hypotheses_rejected=842
receipt assertions_evaluated=6330
receipt counterexamples_discovered=0
receipt independent_decoder_comparisons=1595
controls_fiber exit=0
controls by class: {'E': 59425, 'W': 8, 'S': 1}
TOTAL 59434 controls, all passed
receipt models_enumerated=129476
receipt hypotheses_satisfied=57240
receipt hypotheses_rejected=69768
receipt assertions_evaluated=59434
receipt counterexamples_discovered=0
receipt independent_decoder_comparisons=1753
controls_width exit=0
```

## Receipt semantics

- **models_enumerated** — configuration visits at loop levels where an
  assertion or hypothesis is evaluated. Nested levels and revisits in
  distinct sub-loops count separately; one-off named witnesses outside
  a loop are not counted. In the width-necessity loop a model is
  counted *before* the repair hypothesis is tested, so models whose
  side does not repair are counted (previously they left no trace).
  The constant-width loop now enumerates every side instead of
  short-circuiting `any(...)` at the first success.
- **hypotheses_satisfied / hypotheses_rejected** — named antecedents
  evaluated to gate an assertion or as part of a boundary formula,
  listed per suite below. Loops whose antecedent holds by loop bounds
  (e.g. the fiber bridge loop, report/demand sizes ≥ 1) do not count
  a per-model hypothesis; the boundary where that antecedent can fail
  is the degenerate table, which does count it.
- **assertions_evaluated** — `check()` calls. This is the historical
  TOTAL each suite printed.
- **counterexamples_discovered** — `check()` calls whose condition was
  False (counted before the assertion raises, so a failing run would
  carry a nonzero count with a nonzero exit). Positive-detection
  obstruction witnesses are not counterexamples to the claimed
  theorems and are not counted here.
- **independent_decoder_comparisons** — assertions comparing two
  independent decision procedures. Fiber: brute-force total-decoder
  enumeration vs the constructive decoder decision. Width: side-repair
  kernel criterion vs brute-force decoder existence, and brute-force
  existence vs the constant-width closed form. Brute force vs a
  literal expected value in a named witness is a regression assertion,
  not an independent comparison, and is not counted.

## Counts

| metric | controls_fiber.py | controls_width.py | total |
|---|---:|---:|---:|
| models_enumerated | 3,796 | 129,476 | 133,272 |
| hypotheses_satisfied | 449 | 57,240 | 57,689 |
| hypotheses_rejected | 842 | 69,768 | 70,610 |
| assertions_evaluated | 6,330 | 59,434 | 65,764 |
| counterexamples_discovered | 0 | 0 | 0 |
| independent_decoder_comparisons | 1,595 | 1,753 | 3,348 |
| exit code | 0 | 0 | — |

### Breakdowns (auditable against the loop bounds)

Fiber models 3,796 = named degenerate cases 10 + degenerate table 43
(|X|≤2, |R|,|Q|≤2 incl. 0) + bridge 1,537 + refinement 1,088
(64 report pairs + 512 joint-least triples + 512 demand cases)
+ pigeonhole 1,114 (1+8+81+1,024) + cycle witnesses 4.

Fiber hypotheses: decoder-type-nonempty in the degenerate table
41 satisfied / 2 rejected; joint-least antecedent (r refines p and q)
104 / 408; coarsening gate (p refines q) 224 / 288; fiber-constant at
q (evaluated only when p refines q) 80 / 144. Sums: 449 / 842.

Fiber independent decoder comparisons 1,595 = bridge 1,537
+ degenerate table 43 + named degenerate 10 + pigeonhole sharpness 4
+ empty-demand witness 1.

Width models 129,476 = collision level 216 + side level 1,728
+ width-necessity 127,008 (16 reports × 81 demands × (1+16+81) sides
for k=1,2,3) + constant-width 524 (25 (m,k) pairs + 499 sides).

Width hypotheses: the width-necessity antecedent `side_repairs`,
57,240 satisfied / 69,768 rejected (sum = 127,008 necessity models).
Satisfied equals the necessity assertions evaluated; rejected models
are now counted as models with no assertion, which is why width
models (129,476) far exceed width assertions (59,434). No other width
loop gates an assertion on a hypothesis.

Width independent decoder comparisons 1,753 = side-repair kernel vs
brute force 1,728 + constant-width brute force vs closed form 25.

## Reconciliation against prior reported counts

Prior: 6,277 (fiber) + 59,434 (width) = 65,711 assertions.
Now: 6,330 + 59,434 = 65,764 assertions. Delta **+53**, all in fiber:

- +43 (class E): exhaustive degenerate table, |X|≤2, |R|,|Q|≤2
  including 0 — sizes the old bridge loop never enumerated (it started
  at 1), which is exactly where the `or True` bug lived.
- +10 (class W): named degenerate regression cases (below).

Width assertions are unchanged at 59,434 (E 59,425 / W 8 / S 1);
instrumentation there added model/hypothesis/comparison counting and
removed the constant-width short-circuit, but added and removed no
assertions. Fiber classes moved E 6,261→6,304, W 15→25, S 1→1.
Models/hypotheses/comparisons were not previously reported; their
appearance is new instrumentation, not new coverage, except for the
53 fiber assertions above and the constant-width sides now fully
enumerated rather than short-circuited (same 25 assertions).

## Item 8: factorization helper fix

`factors(carrier, reports, pi, need)` had, for an empty carrier,
`return len(reports) == 0 or True` — always True. It now takes the
declared demand codomain, `factors(carrier, reports, demands, pi,
need)`, and decides total-decoder existence by brute-force enumeration
of all functions reports → demands (the `controls_width.py`
`decoder_exists` approach). Degenerate cases fall out of the
enumeration: empty reports yield exactly one (empty) decoder for any
demands including empty; nonempty reports with empty demands yield no
decoder even on an empty carrier. Report/demand values outside the
declared codomains are refused as ill-formed. An independent
constructive decision, `factors_constructive`, builds the decoder (or
refuses on empty demands / fiber conflict); the two are compared in
the bridge loop, degenerate table, named cases, and sharpness checks
(1,595 comparisons, all agreeing). The bug was latent in the old
exhaustive loop because report/demand sizes started at 1, so the
empty-demand case was never enumerated; on an empty carrier with
nonempty demands the old `True` happened to be correct.

Named degenerate regression results (brute force = constructive =
expected in every case):

| carrier | reports | demands | decoder exists |
|---|---|---|---|
| ∅ | ∅ | ∅ | True (empty decoder) |
| ∅ | {0} | ∅ | **False** (no Unit→Empty; old code: True) |
| ∅ | {0,1} | ∅ | **False** (old code: True) |
| ∅ | ∅ | {0} | True (empty decoder) |
| ∅ | {0} | {0,1} | True |
| ∅ | {0,1} | {0} | True |
| {0} | {0} | {0} | True |
| {0,1} | {0} (const report, id demand) | {0,1} | False |
| {0} | ∅, report value 0 undeclared | {0} | False (ill-formed) |
| {0} | {0} | ∅, demand value 0 undeclared | False (ill-formed) |

The exhaustive degenerate table additionally verifies, for all
|X|≤2, |R|,|Q|≤2 (43 models; size triples with |X|>0 and |R|=0 or
|Q|=0 contribute no models, since no report/demand functions exist):
brute force = constructive = fiber-constant ∧ decoder type R→Q
nonempty (R empty or Q nonempty).

## Round-2 width controls (2026-12-13)

controls_width.py now **64,639** (E 64,610 / W 28 / S 1), exit 0;
models_enumerated 134,661, assertions 64,639,
independent_decoder_comparisons 6,937. Delta +5,205 assertions:
exact-width iff exhaustive over all reports (values in 2) × demands
(values in 3) on 4-carrier × k=0..3 (5,184, brute-force side
enumeration vs W≤k closed form, counted as decoder comparisons),
empty-carrier width-0 (1 E), reuse-across-fibers + Fin1 refusal +
binary minimality W=0..16 (20 W). controls_fiber.py unchanged
6,330. Combined assertions 70,969.

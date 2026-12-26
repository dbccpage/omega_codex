# MUSE-IR-004 Checkpoint 4 — Report

**Historical report:** recorded metrics and the legacy 564-byte receipt refer to the pre-integration prototype. CP4 now uses the CP2 solver/checker and input-bound v1 receipt via `core.py`/`run.py`. The legacy receipt has been retired; these historical metrics are not current verification receipts.

AuthorityEffect: None. Nothing pushed. Work confined to `~/workspace/muse_ir004/cp4/`.

**Starting state / self-containment.** At start, `cp2/` contained only an
empty `fixtures/` directory and `cp3/` was absent. Checkpoint 4 therefore
proceeds independently: `core.py` implements a minimal finite
quotient solver + independent checker inline. The checker does not call the
solver and imports nothing from cp2/cp3. Definitions here must be reconciled
with cp2/cp3 when they exist; that reconciliation has not happened.

## Strongest surviving claim

For a finite deterministic system with readout and known probe P, the
coarsest marked stable partition is the unique coarsest sound quotient: it
merges exactly the states no word distinguishes. This survived transfer to
three held-out systems (below), seven scripted attacks, and a clean-checkout
replay with byte-identical receipts. The checker verifies the one-step
hypotheses (marked, stable, distinguishing witness for every cross-block
pair); preservation under all words then follows by induction on word
length, which is argued in `SUMMARY_PAGE.md`, not machine-checked here.

## Strongest failed claims

- Name search as a promotion strategy: 6 false promotions out of 7
  reject-truth statements on the frozen set.
- Normalized-tree matching as a decision procedure: 0 false promotions but
  7 of 7 reject-truth items left unresolved. Unresolved is not a correct
  negative; its correct-negative count is 0.
- The erased-refusal selection model: lawful on `031F` where the real
  semantics refuses. Transfer fails without refusal as an outcome.
- The fresh-literal weakening: merging probe-distinct states passes every
  check once "P known" is dropped. The weakened statement is not the claim.
- The over-refined partition's coarsest claim (the partition itself remains
  sound; soundness and coarsestness are separate claims).
- Reader test: **unperformed** — no independent reader was available. See
  the honestly-labelled simulation below; it does not count as a reader test.

## Smallest witnesses

- Probe weakening: 2 states, 1 letter, identical readout, self-loops,
  differing only in P. Distinguishing word: empty. Smallest possible (one
  state has no pair to merge).
- Quantifier: [7] ∀z agreement false, [8] ∃z agreement true (empty word),
  [9] z = `a` the counterexample to [7] that leaves [8] untouched.
- Held-out length: `aa` is the minimal distinguishing word in transfer
  case A; all 3 shorter words enumerated, none distinguishes; BFS layering
  certifies minimality.

## (10) Transfer — `transfer.py`, all assertions passed

- **A, length ≥ 2:** 6-state chain over alphabet {a, b} (b self-loops).
  Minimal distinguishing word for (x, y) is `aa`. Coarsest partition
  `(('x',), ('x1',), ('x2',), ('y', 'y1', 'y2'))` accepted; naive merge
  rejected (block `(x1, y1)` unstable under `a`).
- **B, redundant state:** p, q merged in `(('p', 'q'), ('r',))`;
  distinguishing witness: none. Reachable-pair closure
  `{(p,q), (q,p), (r,r)}` agrees on readout+probe everywhere — the closure
  is the proof no word distinguishes them.
- **C, typed occurrence selection:** occurrences `(10,Int,A)`, `(10,Int,E)`,
  `("x",Str,B)`, `(20,Int,C)`; actions are indices into the remaining list
  plus finish; 194 reachable states. Invalid intermediate index (`03`:
  index 3 with 3 remaining) transitions to absorbing refusal with readout
  `REFUSAL`; the partial selection is not promoted (`0F` →
  `REFUSAL_UNLAWFUL`). Order is visible (`01F` vs `20F`), source binding is
  visible (`01F` sources (A,B) vs `11F` sources (E,B), same values), and the
  joint constraint bites (`00F`, two Ints, jointly unlawful though each step
  is locally valid). Refusal is a genuine distinguishing outcome: initial
  state vs after-`0` both read `OK`, word `3` separates them.
  - *Transfers, only under this encoding:* determinism, readout preservation
    under all selection sequences, distinguishing sequences, stable/coarsest
    marked partition, refusal as observable outcome.
  - *Does not transfer automatically:* ordered values (lost under a
    set-valued readout), source binding (lost when sources are erased from
    readout — demonstrated), partial selection (the prefix is state, not a
    lawful response; refusal does not promote it), joint lawful-response
    constraints (known to the checker only because the finish readout
    encodes the joint predicate).
- No LLR-specific rule anywhere: the same generic checker runs on all three.

## (11) Attacks — `attacks.py`, all assertions passed

| Attack | Outcome |
|---|---|
| Quantifier ∀z → ∃z | [7] refuted by [9] z=`a`; [8] true via empty word; merged partition rejected (unstable) |
| Drop "P known" → fresh literal Q | Merge rejected with P known (block mixes probe values); passes only under unbound Q; witness pair, empty word |
| Swap owner | Rejected by signature check; owner is inside the signed payload (toy registry, not a real module system) |
| Change toolchain | Demotion rule recorded: VERIFIED only under the receipt's toolchain; otherwise REPLAY_REQUIRED until replay passes there (rule simulated, not run under a second real toolchain) |
| Vacuous/specialized substitution | Arithmetic fixture true but mentions no carrier/readout → rejected as substitute |
| Alter transition | System digest changes; old partition rejected against altered system (block `(t,t1)` unstable) |
| Over-refine stable partition | Sound, but coarsest claim rejected: no distinguishing witness for cross-block pair (p, q) |

Frozen held-out set: 12 author-constructed theorem statements (typed
ASTs/strings), sha256
`398eb9fb1d3599c20d0f4870616fb160deb495f70617d33a3e0700b6b2298cdc`.
Ground truth: 5 PROMOTE, 7 REJECT. Abstention is never counted as a
correct negative.

| Strategy | Coverage | False promotions | Missed | Correct negatives | Abstentions | Unresolved on REJECT |
|---|---|---|---|---|---|---|
| Name search | 12/12 | 6 | 2 | 1 | 0 | 0 |
| Normalized-tree matching | 4/12 | 0 | 1 | 0 | 8 | 7 |
| Typed detection | 11/12 | 0 | 1 | 7 | 1 | 0 |

The one item typed detection and normalized-tree matching both miss is the
genuine statement given only as untyped prose: both abstain. The frozen set
is small and author-constructed; these numbers measure the strategies on
this set, not in general.

## (12) One-page argument — `SUMMARY_PAGE.md` (546 words, declaration names hidden)

Covers terms, lost distinction, witness [7]/[8]/[9], repair by marked
partition, sufficiency, necessity, smallest failure after weakening (fresh
literal / dropped probe, 2 states), scope, and cost as distinctions, not
bits.

**Reader test: unperformed.** No independent reader was available.
Simulated reconstruction checklist (author simulating a reader from
`SUMMARY_PAGE.md` alone — a simulation, not evidence): terms recoverable ✓;
lost distinction ✓; [7]/[8]/[9] roles ✓; repair ✓; sufficiency sketch ✓;
necessity sketch ✓; smallest weakening failure ✓; scope ✓; cost ✓.
Whether a real reader reconstructs the necessity direction without the
code is exactly what remains untested.

## Reproducible command — `run.py`

Clean-checkout simulation: sources copied to a fresh temp directory, inner
mode replayed twice, argument and receipt rendered.

```
$ cd ~/workspace/muse_ir004/cp4
$ python3 transfer.py   # all assertions passed
$ python3 attacks.py    # all assertions passed
$ python3 run.py        # all assertions passed
```

Outcomes: replay twice byte-identical `receipt.json` (564 bytes, sha256
`e4efee2e95645fbfbdf8c5db179b41b346529717190896a461fffac267f5a9f8`,
receipt_digest `2adc08eb…37be2b8`, partition `[['a','b'],['c']]`);
flipping P invalidates the receipt (system digest `ccb2046d…` →
`310cea34…`) and changes the partition to `[['a'],['b'],['c']]`; receipt
digest verifies and its partition passes the independent checker.

## Metrics (single run, this machine; timing/memory vary between runs)

| Metric | Value |
|---|---|
| Attacks + comparison replay time | 0.0006 s |
| Peak memory (`resource.ru_maxrss`) | 15,740 KiB |
| Evidence bytes (scripts + SUMMARY_PAGE.md + receipt.json; REPORT.md excluded) | 46,471 |
| Receipt size | 564 bytes |
| Selection machine size | 194 reachable states |
| Frozen set | 12 statements (5 PROMOTE / 7 REJECT) |

## Paths

- `~/workspace/muse_ir004/cp4/core.py` — finite system, solver, independent checker
- `~/workspace/muse_ir004/cp4/transfer.py` — item (10)
- `~/workspace/muse_ir004/cp4/attacks.py` — item (11), frozen set, metrics
- `~/workspace/muse_ir004/cp4/SUMMARY_PAGE.md` — item (12)
- `~/workspace/muse_ir004/cp4/run.py` — reproducible command
- `~/workspace/muse_ir004/cp4/receipt.json` — deterministic receipt (564 bytes)
- `~/workspace/muse_ir004/cp4/REPORT.md` — this report

## Next obligation

Independent reader test of `SUMMARY_PAGE.md`; reconcile definitions with
cp2/cp3 when they exist (cp2 was empty, cp3 absent at start); a frozen set
not constructed by the author of the strategies.

## Smallest unresolved question candidate

Must `REFUSAL` (invalid index) and `REFUSAL_UNLAWFUL` (joint constraint
failed at finish) remain distinct readouts in the quotient, or may they
merge without changing lawful-response semantics — i.e., is refusal
*granularity* itself a distinction some lawful continuation can see?

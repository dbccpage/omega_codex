# NSE0 / Symbol Game, experiment sg0

This is a **local research harness**, not a production Omega Engine. Source
baseline: PR #1946, Claude's initial commit `ed76c2fa8f6e49eafb481c7c9991d78b69ebae99`
and first live-round commit `f83b699fddce9d4a853068b68a3aaded6d46c248`.
The seed `NSE0_SG008.yaml`, DDC and Prime implementations, and Woland/Koroviev
role texts remain unchanged. AuthorityEffect: None.

The consolidated Python and research runner live in [Omega Engine Nano](omega_engine_nano/README.md). The [Two Rules campaign](the_two_rules/plan.md) uses Nano for its 20-call schedule. The commands below reproduce the original sg0 experiment.

## Reproduce the offline baseline

From `experiments/sg0`, using Python 3.12+ and PyYAML:

    python run.py --dry-run --finite-only --resume
    python -m unittest -v test_offline.py
    python test_offline.py --demo ./offline_demo_001
    python run.py --review --finite-only --out ./offline_demo_001

Use a fresh demo folder. No provider calls, credentials or paid tokens are used.
Displayed model token counts, adjudications and prices are scripted fixtures;
finite structure and rational cochain checks, generation creation, resume and
receipt replay are real. Fixture claims are not newly discovered mathematics.

The offline integration progresses SG008 -> SG013, halts for human review and
replays all finite receipts. The separate regression suite tests a simulated
interruption and restart, tampering, missing lineage receipts, costs, candidate
versus scoped countermodel status, same-check/non-equivalence, a DDC E move,
and schema refusals. `N` counts distinct new passing checks behind admitted rows, not proved
semantic facts. `N_admitted` and `N_candidate` count rows separately.

With the existing live SG009 and its appended lineage anchor, run
`python run.py --review --finite-only` to recheck the live record directly.
The historical live SG009 is separate from the offline demo. Its recorded three
finite check payloads were all re-executed successfully in this review; no
new live calls were made. The prior ledger includes the failed attempts and
the successful round. The older pytest suite remains available with pytest installed. Its full
five-round kernel fixture requires the repository-pinned Lean 4.35.0 and a
working Linux bubblewrap namespace. It is skipped if that self-test cannot run.
No Lean proof is claimed from finite-only execution. F3 on a finite receipt
means a check on that finite structure, not a general theorem.

## Host boundaries

- Adjudicator acceptance/faithfulness is model-judged. A passing check is
  evidence for its formal payload only, not proof of the prose correspondence.
  A finite countermodel must have an explicitly false formula and meet all
  supplied true formulas. Exhaustive checks with no model of the hypotheses
  are inconclusive, not refutations.
- Resume checks the contiguous generation chain, parent/child SHA-256 receipts
  and preservation of earlier lines. These hashes detect accidental edits
  against the local ledger; they are not signatures or an external trust anchor.
  An orphan child or stale writer lock requires operator review.
  Old experimental outputs lacking parent hashes must not be silently adopted.
  The existing SG009 has one explicit post-hoc lineage anchor appended to its
  original ledger after comparing the exact original h1 to the seed and
  replaying all three stored finite countermodels. Its original YAML and
  original score (N=10 rows) are unchanged; the distinct-check restatement is N=3.
- Lean execution is only attempted with Linux bubblewrap, the toolchain mounted
  read-only, a separate writable temporary directory, no home/repository mount,
  and unshared network namespace. No unsandboxed fallback. On Windows use
  finite-only mode until an isolated environment is available. This isolation
  path has not yet been executed successfully in the review environment.
- Live transport intentionally refuses with LIVE_TRANSPORT_UNAVAILABLE.
  The previous direct Python OpenRouter socket violated the repository
  single-call-site rule and had no proven worst-case liability contract.
  Wire the canonical native provider relay and establish a price/context/output
  contract for the requested model before enabling live calls. Do not restore
  direct HTTP or substitute a model. The current scripted reservation ledger is
  NOT a certified provider spending ceiling.

## Next gate (before Rust promotion)

1. Restore the missing governance/provider dependency and native relay for
   the exact configured model; validate the full liability contract.
2. Run the pinned isolated Lean self-test and legacy full integration suite.
3. With Jeremy's explicit spend limit, resume the existing real SG009
   through the remaining four rounds to the five-round checkpoint and compare
   unassisted versus assisted reconstruction. Compare exact claim terms,
   new obligations, semantic correspondence, cost and latency.
4. Only after those receipts, port the tested state transitions (packet,
   disposition, evidence, tape, ledger, continuation) to the Rust runtime.
   Leave the 22-seat Woland expansion and prompt-civilization management out
   of this slice.

Unresolved: automated prose-to-formal faithfulness, semantic equivalence,
complete DDC move semantics, verified live liability, live reconstruction and
the isolated Lean integration. These are separate gates, not inferred from a
passing finite harness test.

## Reply format h2 (typed moves)

Rounds 1 and 2 ran on the ten-tag reply. From round 3 the model sends one JSON object,
`{"moves":[...]}`, as a player does in the original Symbol Game. Each move carries its
own checks; a move the host cannot play is refused alone. Earlier generations are not
edited: the host interface h2 is added in a `_h2` file beside the newest one.

Where no isolated Lean exists, `test_sg.py` answers Lean checks from a script. Those
runs test the host rules, not any proof.

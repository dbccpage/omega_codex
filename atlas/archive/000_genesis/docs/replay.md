# Replay the finite examples

From the Omega Codex repository root, run the following command with Python 3 and the two toolchains already installed in elan.

```console
python -B atlas/archive/000_genesis/code/replay.py
```

Use `--python-only` for the finite comparisons, archive controls and axiom-report regressions, or `--lean-only` for the formal examples. The [witness tower checks](../code/tests/test_witness_tower.py) cover finite tag minima, S(3) arity and endpoint exchange, fresh-unary S(4) closure, all coordinate projections of MUB seed 2312, and the overlap bound for the inner phase box. The archive runner reads the deposited MUB leaves directly. The [mirror and character replay](../../../../education/002_sn/code/check_mirror_witnesses.py) checks the four sign characters and the sixteen arbitrary sign tables. The S(n) package also has a [separate retraction regression](../002_sn_mssn/code/tests/test_sn_mssn_checks.py).

The Lean replay compiles each import in a fresh temporary directory and reads each version from its owner's `lean-toolchain`. It checks that the three S(n) source files in the [education strand](../../../../education/002_sn/lean4) match the [retained copies](../001_pregenesis_mssn/lean4), then compiles the education files for the [S(n) discharge](../002_sn_mssn/lean4/SnCarrierDischarge.lean).

| Question | Local Lean comparison | What is supplied |
|---|---|---|
| Can a count determine the first mark? | [History](../lean4/History.lean) compares the histories 01 and 10 and constructs a different answer on the realized image. | A two-position history, a count and the protected question. |
| What does adding a bit or decoding a lift preserve? | [Presentation](../lean4/Presentation.lean) exhibits a separating tag and a decoder accepting an extra input. It checks both historical counterexamples alongside uniform recovery on BasePresentation and emptiness of the declared stage-zero carrier. | The tag, old input type and decoder. |
| How much does separation cost in the three-act model? | [FiniteGenesis](../lean4/FiniteGenesis.lean) proves every list of length less than two fails, exhibits a successful length-two list and reverses it. | The empty state, the three actions and unit cost per action. |
| Can the maintained observer quotient recover a hidden bit? | [ObservedPair](../lean4/ObservedPair.lean) applies the maintained quotient obstruction to a constant report on two values. | A report family and an answer that distinguishes those values. |

The [Python checks](../code/tests/test_eschaton.py) enumerate all eight Boolean answer assignments on three histories and all thirteen action lists of length at most two. They also check erasure, refusal, refinement and the component or cycle lost by an attachment. In the stored-pair challenge they exhibit an unresolved requirement with no fresh target and verify the zero-round bound. The [claim ledger](../paper/paper_claim_ledger.md) distinguishes these finite populations from the more general archived theorems.

The runner requires one complete axiom report for each of twelve named declarations. It reads wrapped dependency lists, checks every name and accepts Lean’s explicit zero-axiom report. [Report regressions](../code/tests/test_axiom_reports.py). The three archive examples use the archive pin, v4.35.0. The maintained quotient example uses the repository pin, v4.33.0. The two module search paths are isolated because `.olean` files belong to their compiler version. Each example typechecks against its actual source owner.

## Historical package checks

The three original packages had separate source and publication checks. The unified research edition uses the replay above. Run a former PDF, notebook, ZIP or release-manifest command only in its linked historical package tree. The historical checksum manifests retain the original filenames and digests.

The 030 custody checks still compare retained files against the original manifests. Two retired source records are read as exact blobs from the consolidation parent. The old manuscript and its cited destinations can be checked together at that revision. The archive already differed from two custody expectations at the consolidation parent, including the Lean toolchain digest and the saved inventory digest. These are separate from the mathematical examples. [Source concordance](sources.md#source-records)

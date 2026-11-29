# Replay the finite examples

From the Omega Codex repository root, run the following command with Python 3 and the two toolchains already installed in elan.

```console
python -B atlas/archive/000_eschaton/code/replay.py
```

Use `--python-only` for the six finite comparisons and axiom-report regression tests, or `--lean-only` for the formal examples. The script compiles each import in a fresh temporary directory and reads each version from its owner's `lean-toolchain`. It checks that the three S(n) source files in the education package match the retained 010 copies, then compiles the education files for the 020 discharge.

| Question | Local Lean comparison | What is supplied |
|---|---|---|
| Can a count determine the first mark? | [History](../lean4/History.lean) compares the histories 01 and 10 and constructs a different answer on the realized image. | A two-position history, a count and the protected question. |
| What does adding a bit or decoding a lift preserve? | [Presentation](../lean4/Presentation.lean) exhibits a separating tag and a decoder accepting an extra input. It checks both historical counterexamples alongside uniform recovery on BasePresentation and emptiness of the declared stage-zero carrier. | The tag, old input type and decoder. |
| How much does separation cost in the three-act model? | [FiniteGenesis](../lean4/FiniteGenesis.lean) proves every list of length less than two fails, exhibits a successful length-two list and reverses it. | The empty state, the three actions and unit cost per action. |
| Can the maintained observer quotient recover a hidden bit? | [ObservedPair](../lean4/ObservedPair.lean) applies the maintained quotient obstruction to a constant report on two values. | A report family and an answer that distinguishes those values. |

The [Python checks](../code/tests/test_eschaton.py) enumerate all eight Boolean answer assignments on three histories and all thirteen action lists of length at most two. They also check erasure, refusal, refinement and the component or cycle lost by an attachment. In the stored-pair challenge they exhibit an unresolved requirement with no fresh target and verify the zero-round bound. The [claim ledger](../paper_claim_ledger.md) distinguishes these finite populations from the more general archived theorems.

The runner requires one complete axiom report for each of twelve named declarations. It reads wrapped dependency lists, checks every name and accepts Lean’s explicit zero-axiom report. [Report regressions](../code/tests/test_axiom_reports.py). The three archive examples use the archive pin, v4.35.0. The maintained quotient example uses the repository pin, v4.33.0. The two module search paths are isolated because `.olean` files belong to their compiler version. Each example typechecks against its actual source owner.

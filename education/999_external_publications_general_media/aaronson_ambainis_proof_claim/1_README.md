# The claimed proof of the Aaronson–Ambainis conjecture

This folder covers one paper and one public question.

- **The paper.** D. Turturean, *A proof of the Aaronson–Ambainis conjecture*, 6 November 2026, with a Lean 4 formalization at https://github.com/physical-superintelligence/aaronson-ambainis (checked at commit `2a6ceaef`).
- **The question.** A Threads user asked whether the proof will stand up to scrutiny.

**Short answer.** On the evidence, yes. The Lean statement is the conjecture as printed, the formal proof is complete and builds, and every step we could test holds. Details and what each claim rests on are in `5_dissection.md`.

## The files, in reading order

| File | What it is |
|---|---|
| `1_README.md` | This page. |
| `2_dag.json` | The plan as a graph. **Goals** say what we want to finish. **Claims** say what we think is true, each tagged witnessed, derived or supplied, with what it rests on and the check that tests it. **Withdrawn** lists claims we got wrong. |
| `3_paper.md` | Where to get the paper, at the exact commit checked, with its SHA-256. |
| `4_replies.md` | Four posts for Threads, each at most 500 characters, that teach how to check a claimed formal proof. |
| `5_dissection.md` | The write-up: the statement, the argument in plain terms, the Lean record, known obstructions, and what would change the verdict. |
| `8_checks.py` | Numeric checks of every link of the proof on small cubes, plus the reply lengths. |
| `8_proofs.lean` | Our own Lean checks, run inside a build of the authors' repository: the axioms, the exact statement, and a concrete instance showing the hypotheses can be met. |

## Two rules

- **A claim stands only on its record.** That means our own build, our own reading of a quoted line, an exact derivation, or a passing check. Agreement between reviewers counts for nothing.
- **Keep the mistakes in the open.** A claim a check overturns moves to withdrawn in `2_dag.json`, with its reason.

## Running the checks

```
python -I 8_checks.py              # every link, about 20 seconds (numpy, scipy)
python -I 8_checks.py --selftest   # makes the tight inequalities 5% stricter and halves b_j; each must fail
```

For `8_proofs.lean`: clone the authors' repository at the commit above, run `lake build`, copy `8_proofs.lean` into it and run `lake env lean 8_proofs.lean`.

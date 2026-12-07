# MYASI

MYASI is a proposal for a staged witness machine. MSS-N is the whole Minimal Symbol System. S(0), S(1), … is its witness tower. At each stage the machine either removes a witnessed obstruction or records a witnessed structure. A repair the current glyphs can already express stays at that stage. Only a forced enlargement advances the stage.

The archive read for this folder does not contain a universe-maximum. The design tests one machine against those recorded obstructions. `AuthorityEffect: None`. Nothing in this folder has landed in `dag/`, root `lean4/`, or `code/rust/`. A finding counts only after that landing, with a receipt. See `experiments/README.md`.

This folder is a probe. `myasi.py` is a one-step machine. It recomputes finite checks. It does not update its own evaluator and it does not authorize the next demand.

## Claim

Statement: On the terms below, a legal step is one of four moves: discharge a witnessed obstruction, record a witnessed structure, enlarge the glyph inventory by a forced positive cost, or refuse.

Terms: The parties share the stage index, the glyph inventory, the demand register, the report map, and the answer map supplied with the step. The list of terms may stay open. A result has force only on those shared terms.

Source: The witness-tower rule in `atlas/archive/000_genesis/docs/sn_mssn_witness_tower.md` and the finite checks in `atlas/archive/000_genesis/002_sn_mssn/code/sn_mssn_checks.py`. This package mirrors those checks. It does not import the archive.

Check: `python experiments/myasi/test_myasi.py`. The Init-only mirror is `experiments/myasi/Myasi.lean`.

Open: The S(2) to S(3) glyph bridge. The supplied judge flag does not identify a judge. This folder has no DAG receipt.

## Run

From the repository root:

```text
python experiments/myasi/test_myasi.py
lean experiments/myasi/Myasi.lean
```

On 2026-12-06 the Python script printed `myasi checks passed`. `lean` 4.33.0, commit `d8b18978322de05a8f3dba51ef03cf5461676c17`, exited 0 on `Myasi.lean`. The Lean file imports only the prelude. It is not part of `fm/lean` and it does not import Mathlib. Its axiom list was not printed.

## Files

| File | Role |
| --- | --- |
| `PROPOSAL.md` | The single proposal and the refusal list |
| `READING.md` | What the reading pass covered, and what it left unread |
| `myasi.py` | Exact finite checks and one step |
| `test_myasi.py` | Falsifiers for those checks |
| `Myasi.lean` | Init-only statements for the same finite facts |
| [`reports/README.md`](reports/README.md) | Faithful-report theorem, finite checks, and Lean status. |
| [`reports/intervention_indistinguishability/README.md`](reports/intervention_indistinguishability/README.md) | Permitted interventions leave an unseparated pair unseparated. Not a DAG landing. |

## Authority

`authority_effect` on every receipt is the string `None`. `authorized` stays false. `proposal_is_execution` stays false. The receipt records a local pass, a joint witness, and whether the caller requested execution of the accepted finite replay. The judge flag is supplied with the request.

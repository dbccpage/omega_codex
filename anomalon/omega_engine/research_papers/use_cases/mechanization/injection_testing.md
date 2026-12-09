# Injection testing for anomalonpy Lean gates

A gate is not proven because it is green. It is proven only when it
fails on the exact defect it claims to catch, then recovers when the
defect is removed.

This is the house standard from 19L57G1, applied to *this* repo.
It does not import Fable. It does not edit 19L57G1.

AuthorityEffect: None. Passing the suite does not close estate A001
and does not promote anything.

## What an injection is here

A minimal reversible change that makes one claim false and leaves
every other gate's domain intact. The test succeeds only if:

1. the target gate fails,
2. the failure names the injected object,
3. after reversal the same gate is green again,
4. no other gate's receipt is silently rewritten.

"Observed to pass" is never evidence. "Failed on the injected defect,
then recovered" is.

## How to inject cleanly

1. Localise. One file, one line, one token if possible.
2. Name the probe (`PinProbe.lean`, `INJECTION:`).
3. Do not regenerate pins or receipts while the injection is live.
4. Capture the exit code and the line that names the object.
5. Reverse and re-run.
6. Prefer temp copies over editing the working tree.

The runner in `injection_suite.py` injects only inside a temporary
directory. It never writes a probe into `lean4/` or the campaign
packet.

## Gates this repo actually has

| Gate | Where | What it claims |
|---|---|---|
| Sorry walk | `LeanGateAuditorUseCase` | filesystem walk of `*.lean`, counts `\bsorry\b` outside `--` lines |
| Inventory parse | `_audit_inventory.py` | path records; hash lookahead stops at the next path |
| Fable pin | `_audit_inventory.py --fable-repo` | pin is a commit, or it is labelled unverified |
| Lake build | `lake build GrokPdNight20260814` | modules elaborate (self-reported; not in this suite) |

Bool-flag Lean theorems named `inject_*_fails` are not injection
tests. They do not manufacture a defect in the gate.

## Suite (what the runner proves)

| Injection | Expected |
|---|---|
| Add `PinProbe.lean` containing `sorry` | sorry auditor fails and names `PinProbe.lean` |
| Same tree after deleting the probe | sorry auditor passes |
| `-- sorry` only in a comment | auditor stays green — residual: comments are invisible |
| `abbrev Free := True` (Lea vacuity) | sorry walk stays green; vacuity scan names `Free` |
| Missing inventory hash next to a hashed neighbour | parser must not inherit the neighbour hash |
| `--fable-pin` all-zero without a repo | status is unverified, not a verified commit |

## What this cannot prove

- That the 324-file inventory is the right mathematical object.
- That `lake build` of the root sees a type error in a file the root
  does not import. That residual is still live here, as in Fable.
- That a reviewer will follow a template.
- Completeness of a regex sorry scan. A `sorry` in a block comment
  or a wrapped line may still slip.

## Command

```powershell
py -3.12 -m pytest anomalon/omega_engine/operations/tests/lean_application/test_baseline_compare.py -q --basetemp=scratch/pytest_tmp
```

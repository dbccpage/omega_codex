# Codex follow-up for the last-literal report

AuthorityEffect: None.

Independent hostile testing remains pending. This note is the handoff, not a test result.

## Still open

- Reproduce `lake build "Aleph.«0.8.1.0.4.LastLiteralReportReadout»"` from the root package `omega_codex` on the PR head, using Lean `v4.33.0`.
- Differentially compare this reference script with the Lean `llrOfRows` and `llrCheck` definitions. The script does not call Lean.
- Mutate the checker implementation. The seven candidate certificates in the reference script do not do that.
- Stress inputs beyond length 4 and the alphabet `{0,1,2}`.
- Prove restriction composition on one flattened occurrence-index list. `restrict_then_restrict` only chains decode, select, and normalize.
- Add a wrapper if a swarm receipt or cache must bind the certificate to the ordered source list and the input identity. The Lean examples do not implement that wrapper.
- Print axioms for the public declarations listed as pending in `evidence/receipt.v1.json`. The current log covers only declarations that already contain `#print axioms`.
- Do not treat `incremental_is_batch` as an incremental algorithm or a performance result.
- Do not treat acceptance of `normalizedRows` as acceptance of an inconsistent original table.

## Superseded log

`evidence/superseded/llr-laws2-contains-sorryAx.txt`, when present, is an earlier failed elaboration. It is not acceptance evidence. Do not mix its axiom lines with the receipt.

# PR #107 review and fixes

Reviewed S2 head `9f083eeb155f23606515daad9d0fa5ef3fc2dadc`. Integrated
current main `a608dbcc76d3ea771fa8f6834671807ecbff8ae3` before final validation,
including its already-reviewed evidence relocations. This review fixes S2 and
one stale integration-test pin; it does not implement S3 or alter mathematics.

## Fixed findings

**P1 — saved ordinary results could not be read back.** `RunOutcome` used
Serde's derived internally tagged enum decoder with `RawValue`. That decoder
buffers fields into a representation that cannot deserialize `RawValue`.
Consequently a normal successful pure evaluation could emit a receipt that
`Receipt::parse` rejected with `invalid type: newtype struct, expected any valid
JSON value`. Existing tests parsed saved C5 receipts but rechecked ordinary
receipts directly in memory, missing this path.

The outcome decoder now reads its JSON map directly, retaining raw value
bytes. It still rejects duplicate, missing, unknown, and mixed-variant fields,
including an extra null value on a C5 outcome. Field order may vary without
changing the decoded receipt. Ordinary saved values round-trip through the
public parser, and the CLI saves/replays a pure query result. A resealed changed
ordinary value is rejected by semantic rechecking. The wire shape is unchanged.

**P1 — inferred shared types bypassed compiler resource bounds.** Declared
types had schema limits, but anonymous inferred records and local bindings did
not. Recursive purity checks also did not charge compilation fuel. A short
six-binding source with eight-way type sharing was accepted even though the
final inferred schema expands to 299,593 nodes. Further bindings can make the
unmetered traversal exponentially larger while staying under source/token
bounds; runtime limits cannot stop work performed during compilation.

All inferred types now undergo the same depth and expanded-node checks as
declared types. Every recursive purity check consumes compilation fuel, and
schema size is checked for wrappers as well as record roots. Type-checking
failures retain their work ledger. The regression covers both the six-binding
case and a twelve-binding, sixteen-way case; rejection occurs within the
1,000,000-step compilation cap. This is an operational bound, not a claim that
the counter measures machine instructions or elapsed time.

Both original reproducers failed against the reviewed head before the fixes
and pass afterward. The additional decoder test checks preservation of raw
bytes, reordered fields, duplicate/mixed fields, missing fields, and resealed
value mutation. These are in
[`review_regressions.rs`](../../../../../../code/rust/autop_s2/tests/review_regressions.rs).

**P2 — current main carried a stale critique-table byte pin.** The integrated
workspace run failed `data_file_bytes_match_the_conversion`: PR #106 had
rewritten active receipt links in the supplied table without updating the
test's digest. Applying exactly 144 reviewed `docs/` → `lean_receipts/` path
mappings to the table at `53b5e882` reproduces current main's normalized bytes
exactly. [critique_pin_audit.json](critique_pin_audit.json) records that check.
The test's pinned digest is updated; the supplied data and historical manifests
are not rewritten. This is an integration fix, not a new mathematical slice.

## Evidence and compatibility

The updated contract explicitly includes the inferred-schema bound and purity
fuel policy, so its digest changes. Original S2 receipts, reports, and manifests
in the parent directory remain unchanged at their original revision/digest.
Fresh review demonstrations and command results live here. Current verification
does not relabel an older contract's receipt as current evidence.

S1 source, its contract/checker, and all Lean theorem sources remain unchanged
by these fixes. The ordinary outcome remains an `Evaluated` value; only the
independent C5 checker can validate a repair. Rechecking still regenerates S1
source and uses an issued-reading ledger. Host authority remains a trusted
immutable fixture, not cryptographic or physical authentication.

The review covered parsing/type checking, receiver normalization, relational
evaluation, resource accounting, capability/evidence boundaries, receipt
parsing, CLI persistence, and gate integration. No further blocking issue was
found in that review; this is not a proof of the complete interpreter.

Final commands, exact source/evidence hashes, durations, and counts are in
[results.json](results.json). The local-gate wrapper is unavailable, so its
underlying commands are run directly. The Rust workspace and both required
AutoP gates are checked, together with pinned `lake build`, the additional C5
Lean census tests, and fresh verification of the three existing C5 theorem
receipts. Local raw logs are under `.lake/pr107_review/`.

The existing Lean statements remain those described in the original
[S2 report](../REPORT.md#lean-statement-and-axiom-boundary): finite minimum
permitted edits, report separation under feasibility of both completions, and
minimum worst-case read price for the supplied three instruments. Their
25 public declarations use axioms within `propext` and `Quot.sound`; their fresh
per-declaration dependencies are in [lean_checks.json](lean_checks.json).
No new Lean theorem or axiom is introduced here.

| Final check | Actual result |
|---|---|
| Offline Rust workspace build | Passed |
| Offline Rust workspace tests, `--no-fail-fast` | 3,476 passed; 0 failed; 6 ignored |
| Required S2 gate | 23 passed |
| Required S1 gate, including Lean comparison | 15 passed |
| Additional C5 tests, including Lean censuses | 10 passed |
| Pinned Lean 4.33.0 `lake build` | 385 jobs passed |
| Existing C5 theorem receipts | 25 declarations verified across three modules |
| Saved CLI receipts | Ordinary evaluation and both hidden-chord fixtures replayed |

The S2 gate retains the independent 16-relation / 256-pair oracle, 32 method
inputs, 50,176 C5 executions, and 120 outside-domain residuals. Four of the six
default-ignored checks passed in the explicit gates above. The historical
audit-gate check and opt-in 42-Lean-mutant suite remain unrun. No passing count
here includes either of those unrun checks. The two failed original reproducers
and the first workspace failure are recorded separately from final results.

S3 must separately propose exactly which typed core and lowering properties
will be formalized. Passing this review does not turn ordinary evaluator replay
or the existing finite corpora into a general compiler-preservation proof.

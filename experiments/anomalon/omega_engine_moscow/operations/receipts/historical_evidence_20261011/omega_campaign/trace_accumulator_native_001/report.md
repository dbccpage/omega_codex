# Checked trace-distance accumulator follow-up

AuthorityEffect: None. Windows-only, offline, affected verification.

Tested source: 4ff77c231d3b98987e39717a4f224cf883d2e3e9.
Tree: 88c3a711c22d7d86236be2dedc0aeeb19e62d2d1.
This follow-up closes the previously unexercised DistanceArithmetic guard by
extracting the actual calculation into a private helper. It does not forge a
density admission or a spectral certificate to force a public API path.

Three finite f64::MAX values overflow the sum of their half-absolute values.
Nonfinite inputs are also refused. A separate positive arithmetic fixture
retains three quarter-ULP contributions that naive addition rounds away;
the compensated total is the next f64 above one. Python Fraction independently
derives that rounded expectation. These helper inputs are not claimed to be
valid density-matrix differences.

The complete owning-package run executed 346 cases: 345 passed. All 285 library
cases, 18 documentation witnesses, 11 Python migration/custody cases and
all-target Clippy passed. The transport declaration remains the sole registry
failure. No prior test source is relabelled as the follow-up.

Ten affected native mutations each failed one completed named test, including
the arithmetic guard, compensation, real dispatcher, all contributions,
half/absolute factors, underflow and unclamped output. The isolated baseline
and byte-identical restoration each passed 285 library tests. Producer commands,
tool/binary identities, raw bytes and original/applied/restored hashes are retained.

extraction_scope.json proves byte-identical admission and result-construction
blocks and the exact moved arithmetic body, apart from indentation and its input
name. It does not assert general equivalence or grant new credit to the earlier
31 mutation receipts, which remain at source 88078c00be1efaf92d34c6cb1767dd1d02d311eb.

The full-input audit still has 1,423 Rust sources, 29 reviewed bindings and
1,394 unbound sources, with no findings on reviewed pairs. Overall status
remains STATIC_INCOMPLETE. The 78 reviewed / 253 unreconciled projection corpus
is unchanged. Other ownership, schema, council, measurement and migration
defects remain explicit.

Next: reconcile and implement real finite transport behavior and replace its
vacuous tests, then continue all M1-M5 native integration and migration work.
No campaign-completion, exact rounding enclosure, physical-state, primary-score,
actor, workload, arbitrary-code sandbox, Linux or live-provider claim.

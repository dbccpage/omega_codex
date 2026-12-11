# Optimization-safe DDA packet-type admission

AuthorityEffect: None. Windows-only, offline, no native or live-provider claim.

Before repair: 1c14a480965c68607fe533672bb3ad77da9e9894, tree
73610348b8dd4b49dd7624cb807704ac4d29c074. Normal Python rejected eight invalid
cases, but both -O and -OO accepted all eight. Each fresh interpreter made nine
standalone observations; these are not nine pytest tests.

Repaired source: a679378d22dde5f07ad05f20263fb4b756ebcf93, tree
f6aa8bcac42d15ea5d9f2e3f6301dbdeb1a1ff06. The affected clean batches passed
31 governance/frontend/import-boundary cases and 28 legacy DDA cases.
A separate isolated baseline and byte-identical restoration each passed the
25 new packet/frontend cases. These overlapping populations are not additive
coverage claims. Python used eight workers, importlib mode and external temp
directories; no skips, setup errors or zero-test populations received credit.

The historical assert_packet_type_separation name remains callable and returns
None on exact-type admission. Explicit DDAPacketTypeError replaces AssertionError
for invalid arguments and preserves DDA_PACKET_TYPE_MISMATCH, the expected role
and AuthorityEffect None. It never formats or reads a rejected input object.
Exact types, not isinstance, reject subclasses and spoofed class attributes.
PfpFrontendEngine now checks the proposal before reading fields or raw input.

The four descriptive packet dataclasses, tape validator and versioned DDA dialects
are AST-identical to the pre-change source. Windows LF rules normalize the three
edited production files and the new witnesses; this is not a wire-identity change.
The unrelated false-green helper is unchanged. Exact-role classes already imply
distinct objects, so the removed final alias assertion was redundant.

Ten isolated source bypasses each failed its one named, completed pytest witness.
The journal contains exact original/replacement anchors and byte-identical restore
digests. Removing frontend wiring fails independently of calling the helper.
The first frontend patch also lost trailing blank lines; the byte precondition
refused it before tests. Its separately captured reproduction has zero test and
zero mutation-kill credit. The successful retry preserved those bytes.
The first surface observer used an incorrect display root and remains FAILED;
the corrected observer's successful output is retained separately.

Packet obligations remain open. The unchanged declaration
urn:omega:contracts:dda_packets:v1.0.0 claims the Rust file-contract schema but
has no crate or file binding. Its named missing-field findings remain; no invented
Rust owner or historical identity rewrite hides them. The frontend's nonempty
field and substring checks are lexical heuristics, not integrity or semantic proof.
Mutable packet flags and arbitrary authority strings remain descriptive data.
Nested proposal/fidelity bindings, operational schema reconciliation, actual
semantic consumers and legacy migration need further implementation.

The retained Git-object searches are exact pre-change Python literal matches,
not a complete transitive or dynamic call graph. No actor license, native workload
completion, release authority, Linux portability, full governance coverage or
M1-M5 completion is established. Continue the full campaign on draft PR 258.

# Reading the map: the derivation graph and a receipt

> After this page you can open the project's graph of results, tell a checked entry from an owed one and from a pencilled plan, and read a receipt that pins what a proof check actually looked at.

## The toy

Picture a very large family tree. Every person on it must show a birth certificate before they are allowed on the tree. Most entries have one. A few entries say "certificate owed: we have not produced it yet, and here is exactly what is missing". A last group are pencilled in at the bottom with the note "planned, nobody has been born yet". A few people do have a certificate, but it carries a footnote: "valid only if the owed certificate of that other person is granted". The tree is the project's graph. The certificate is a receipt.

The toy stops matching in one place. A real family tree records who was born from whom. The graph also records who *assumes* whom (an "admission" edge), so some arrows mean "this needs that taken on trust".

## Play with it

1. Open `dag/derivation_dag.json` in any text viewer. Find the entry with id `DER-01`. Read its title and its one-sentence statement. Look for the fields `bucket`, `status_detail` and `artifacts`. That is a person with a birth certificate.
2. Find `OWE-01`. Its bucket is `OWED`. Instead of a theorem list, its statement says what is supplied from outside (here: the Lean system itself). That is an owed entry that is honest about being owed.
3. Find `IMG-01`. Its bucket is `IMAGINED`. It points at checked results it would build on, but it has no receipt of its own.
4. Find `DER-12`. It has a receipt, but its `status_detail` is `DERIVED_CONDITIONALLY`. The obvious thing, "has a receipt, so it is finished", fails here: its checked statements are only as good as the owed entries it depends on.
5. Now read the first paragraph of `dag/README.md`, which gives totals. Compare them with a count you make yourself (see the note under the table below). The two do not agree. Printed numbers can go stale; a count you can redo cannot.
6. Open `docs/primitive_difference_verification.json`. Read the top-level names only: `source_sha256`, `toolchain`, `theorems_checked`, `allowed_axioms`, `dependencies`. That is the birth certificate.

## What you just noticed

The graph sorts every entry into three **buckets**. **DERIVED** means a checker accepted it. **OWED** means the project has written down an assumption or open obligation. **IMAGINED** means planned and not yet built. Inside a bucket the field **status_detail** says more, for example "checked by Lean and by a Python script" or "derived conditionally".

A **Lean theorem** is a statement that a strict proof-checking program accepted. Lean does not accept "it looks right"; it accepts a statement only when every step can be mechanically followed.

Even Lean starts from a few built-in assumptions, called **axioms**. The project's receipts list which ones each theorem rests on. **propext** says two statements that imply each other may be treated as equal. **Quot.sound** says things declared "the same" in a quotient may be treated as the same. Both are standard parts of Lean. The project lists them so that nothing unlisted, such as an unfinished proof (`sorryAx`) or a non-constructive choice principle (`Classical.choice`), slips in unseen.

A **receipt** is a small JSON file recording what was checked: the hash (a fingerprint) of the source file, the Lean version, the theorem names and how many there are, which axioms each used, and (in newer receipts) fingerprints of every file the module imports. Change one letter of the source and the fingerprint no longer matches.

A **mutation test** changes a theorem on purpose, by weakening it or dropping an assumption, and demands that the changed version fails to compile. If it still compiles, the original did not carry the content it claimed.

## What the project actually establishes

Counts below are from a read-only Python pass over `dag/derivation_dag.json` at main `9e98e60` with wave T1 (DER-250..256) merged (2026-11-11): `collections.Counter(n["bucket"] for n in d["nodes"])`, likewise for `status_detail`, `layer` and edge `kind`.

| Fact | Status | Where |
|---|---|---|
| The graph has 471 nodes: 399 DERIVED, 62 OWED, 10 IMAGINED | ARGUED (a count, not a theorem); matches the `buckets` block of the same file | `dag/derivation_dag.json` |
| `status_detail` splits as: LEAN4_AND_PYTHON_VERIFIED 392, PYTHON_STDLIB_VERIFIED 1, DERIVED_CONDITIONALLY 6, OPEN_PROOF_OBLIGATION 57, SUPPLIED_HOST_ADMISSION 4, UNFREEZING_CHOICE 1, PLANNED_STAGE 10 | ARGUED (a count) | same file |
| The six conditional nodes are DER-12, DER-22, DER-23, DER-82, DER-188, DER-191 | ARGUED (a count) | same file |
| There are 14 layers, from `0_HOST_AND_ADMISSIONS` through `6_*`, `7_IMAGINED_COSMOS_EXTENSION`, `8_ONE_WAY_OF_SEEING_SEAM` to `9_COMPUTATION_AND_COMPLEXITY` | ARGUED (a count) | same file |
| There are 1472 edges: 592 `requires_admission`, 553 `derives`, 224 `extends_to`, 103 `motivates_bridge` | ARGUED (a count) | same file |
| A validator checks the graph is acyclic, receipts match sources, and every admission has a provider | ARGUED (script check, not Lean) | `scripts/validate_derivation_dag.py`, described in `dag/README.md` |
| Receipt of `PrimitiveDifference`: 26 theorems, allowed axiom `propext`, toolchain `leanprover/lean4:v4.33.0` | ARGUED (recorded by the checker script; Lean accepted the theorems when it ran) | `docs/primitive_difference_verification.json` |
| Every Lean-backed node needs a theorem list and receipt that agree | ARGUED (script-enforced, not Lean) | `dag/README.md` |
| Test and audit catalogues: the gap catalog audits all 471 nodes for missing tests; the tripartite audit grades Lean, code and prose facets | ARGUED (catalogues of gaps, not new proofs) | `dag/test_gap_catalog.md`, `dag/tripartite_correspondence_audit.md` |

The summary text in `dag/README.md` and in the `claim_hygiene_scope` block of the JSON was brought up to these counts on 2026-11-11 at main `2deba4b` (it had said 75 derived, 12 owed, 97 nodes, which was true earlier), and a test, `tests/test_dag_scope_counts.py`, now fails when the summary text and the JSON disagree. The inventory table in `dag/README.md` is an older partial list of 57 Lean modules; the `lean_inventory` block of the JSON lists all 286, with 8115 theorems.

### The discussion loop

The project works one small slice at a time (`CONTRIBUTING.md`, `AGENTS.md`):

1. A slice is **proposed** with its source, assumptions, intended result, checks and open questions.
2. The user (and a friend, via the user) **discusses** it.
3. They **agree** a direction. Agreement covers that slice only.
4. The slice is **implemented** and checked, and the actual results are reported.
5. The result is **reviewed** before the next slice is chosen.

## What this does not say

- A receipt says that the written statement was accepted under its stated assumptions. It does not say the statement is the right model of anything outside the project.
- DERIVED is not "true in the world". `dag/README.md` itself says structural validation "does not substitute for human mathematical review".
- OWED is not "false". It is a debt that has been written down.
- IMAGINED is a plan. No result should be read off an IMG entry.
- Passing mutation tests show these particular changes are caught. They do not show every weakening is caught.
- A count of nodes is not a measure of progress or of importance.

## Try this next

Pick any `DERIVED_CONDITIONALLY` node and follow its `requires_admission` edge to the OWED node it leans on. Write down in one sentence what would have to be supplied to make the conditional node unconditional. For a harder one, open `docs/zero_equivalence_verification.json` and compare its `import_closure` with the empty one in the `PrimitiveDifference` receipt. Why does a module that imports another need the other's fingerprint too?

## Words used here

- **DERIVED:** checked by Lean and/or a standard-library Python script, with a receipt.
- **OWED:** an assumption or open obligation the project has written down, with an id like `OWE-05`.
- **IMAGINED:** a planned extension, id like `IMG-03`, with no checked result yet.
- **status_detail:** the finer label inside a bucket, such as `DERIVED_CONDITIONALLY`.
- **receipt:** a JSON file pinning source hash, theorem names, axioms and toolchain.
- **hash (SHA-256):** a fingerprint of a file that changes if the file changes.
- **mutation test:** a deliberate break that must be caught.
- **admission:** an assumption taken on purpose and priced openly.

## Where this lives

- [Derivation graph](../../../dag/derivation_dag.json) and [its README](../../../dag/README.md)
- [Test gap catalog](../../../dag/test_gap_catalog.md)
- [Tripartite correspondence audit](../../../dag/tripartite_correspondence_audit.md)
- [CONTRIBUTING.md](../../../CONTRIBUTING.md) and [AGENTS.md](../../../AGENTS.md)
- [Receipt checker script](../../../scripts/check_primitive_difference.py)
- [Example receipt](../../../docs/primitive_difference_verification.json)
- [Import-closure receipt](../../../docs/zero_equivalence_verification.json)
- [Graph validator](../../../scripts/validate_derivation_dag.py)
- [Example mutation test](../../../tests/test_occurrence_ladder_mutations.py)

# Reading the map: the derivation graph and a receipt

> After this page you can open the project's graph of results, tell a checked entry from an owed one and from a pencilled plan, and read a receipt that pins what a proof check actually looked at.

## The toy

Picture a very large family tree. Every person on it must show a birth certificate before they are allowed on the tree. Most entries have one. A few entries say "certificate owed: we have not produced it yet, and here is exactly what is missing". A last group are pencilled in at the bottom with the note "planned, nobody has been born yet". A few people do have a certificate, but it carries a footnote: "valid only if the owed certificate of that other person is granted". The tree is the project's graph. The certificate is a receipt.

The toy stops matching in one place. A real family tree records who was born from whom. The graph also records who *assumes* whom (an "admission" edge), so some arrows mean "this needs that taken on trust".

## Play with it

1. Open the Atlas index (`../../../../atlas/atlas.md#dag-index`, historical path, not in current tree) and follow DER-01 to the ledger. Find its statement, Lean source, and receipt.
2. Open OWE-01 (`../../../../atlas/atlas_claim_ledger.md#owe-01`, historical path, not in current tree). Find what the project supplies from outside: the Lean host.
3. Open IMG-01 (`../../../../atlas/atlas_claim_ledger.md#img-01`, historical path, not in current tree). Find what the project plans to build.
4. Compare DER-12 (`../../../../atlas/atlas_claim_ledger.md#der-12`, historical path, not in current tree) with DER-01. What does the conditional result still need? Follow its `requires_admission` edges in the [DAG JSON](../../../../dag/derivation_dag.json).
5. Open the DER-01 receipt (`../../../../dag/derivations/01_pregenesis/lean_receipts/primitive_difference_verification.json`, historical path, not in current tree). Find the source fingerprint, toolchain, declarations, and allowed axioms.

## What you just noticed

The graph sorts every entry into three **buckets**. **DERIVED** marks a result or evidence record. Read the entry to see what was checked. **OWED** means the project has written down an assumption or open obligation. **IMAGINED** means planned and not yet built. Inside a bucket the field **status_detail** says more, for example "checked by Lean and Rust" or "derived conditionally".

A **Lean theorem** is a statement that a strict proof-checking program accepted. Lean does not accept "it looks right"; it accepts a statement only when every step can be mechanically followed.

Even Lean starts from a few built-in assumptions, called **axioms**. The project's receipts list which ones each theorem rests on. **propext** says two statements that imply each other may be treated as equal. **Quot.sound** says things declared "the same" in a quotient may be treated as the same. Both are standard parts of Lean. The project lists them so that nothing unlisted, such as an unfinished proof (`sorryAx`) or a non-constructive choice principle (`Classical.choice`), slips in unseen.

A **receipt** is a small JSON file recording what was checked: the hash (a fingerprint) of the source file, the Lean version, the theorem names and how many there are, which axioms each used, and (in newer receipts) fingerprints of every file the module imports. Change one letter of the source and the fingerprint no longer matches.

A **mutation test** makes a deliberate change, such as dropping an assumption while keeping the proof. The check expects that version to fail. If it compiles, investigate what the change actually tested.

## What the project actually establishes

At this Atlas revision, the DAG has 527 nodes: 439 DERIVED, 78 OWED and 10 IMAGINED. The 78 owed entries include 67 open proof obligations. The graph records 1,662 edges, including 650 edges for required admissions. The Lean inventory lists 323 modules and 9,427 theorems.

The claim ledger (`../../../../atlas/atlas_claim_ledger.md`, historical path, not in current tree) maps each node to its recorded evidence. Lean checks statements under their stated assumptions. Rust checks can compute finite instances, compare a mirror against an independent baseline, or verify an evidence file. Check which job the linked Rust source performs.

From the repository root, reproduce the structural checks with these commands.

```text
cargo run --offline --locked --manifest-path code/rust/Cargo.toml (historical path, retired/not in current tree) -p checks_g03 --bin validate_derivation_dag
cargo run --offline --locked --manifest-path tools/atlas_receipts/Cargo.toml -- --root . --check
```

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

Pick any `DERIVED_CONDITIONALLY` node and follow its `requires_admission` edge to the OWED node it leans on. Write down in one sentence what would have to be supplied to make the conditional node unconditional. For a harder one, open `dag/derivations/01_pregenesis/lean_receipts/zero_equivalence_verification.json` and compare its `import_closure` with the empty one in the `PrimitiveDifference` receipt. Why does a module that imports another need the other's fingerprint too?

## Words used here

- **DERIVED:** a result or evidence record classified as derived in the DAG. Follow its artifacts to see what was checked.
- **OWED:** an assumption or open obligation the project has written down, with an id like `OWE-05`.
- **IMAGINED:** a planned extension, id like `IMG-03`, with no checked result yet.
- **status_detail:** the finer label inside a bucket, such as `DERIVED_CONDITIONALLY`.
- **receipt:** a JSON file pinning source hash, theorem names, axioms and toolchain.
- **hash (SHA-256):** a fingerprint of a file that changes if the file changes.
- **mutation test:** a deliberate break that must be caught.
- **admission:** an assumption taken on purpose and priced openly.

## Where this lives

- [Derivation graph](../../../../dag/derivation_dag.json) and [its README](../../../../dag/README.md)
- [Test gap catalog](../../../../dag/test_gap_catalog.md)
- [Tripartite correspondence audit](../../../../dag/tripartite_correspondence_audit.md)
- [CONTRIBUTING.md](../../../../CONTRIBUTING.md) and [AGENTS.md](../../../../AGENTS.md)
- Lean receipt checker (`../../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs`, historical path, not in current tree)
- Example receipt (`../../../../dag/derivations/01_pregenesis/lean_receipts/primitive_difference_verification.json`, historical path, not in current tree)
- Import-closure receipt (`../../../../dag/derivations/01_pregenesis/lean_receipts/zero_equivalence_verification.json`, historical path, not in current tree)
- Graph validator (`../../../../code/rust/checks/checks_g03/bin/validate_derivation_dag.rs`, historical path, not in current tree)
- Example mutation test (`../../../../code/rust/checks/checks_g09/tests/test_occurrence_ladder_mutations.rs`, historical path, not in current tree)

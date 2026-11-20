# PGW-CANONICAL-KEY-CLASSIFICATION

Stage: [GENESIS](../stages/GENESIS.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> If a representative map C lies in each regime's isomorphism orbit and is constant on orbits, then C(R) = C(S) exactly when R ≅ S, and an injective serialization of the representatives gives the same criterion for keys (key_classification, conditional on both hypotheses). Companion results remove those hypotheses for the concrete search: equal sorted five-field tuples after relabeling by supplied bijections imply isomorphism (serializedRelabel_sound), and the length-prefixed unsigned 64-bit wire encoding is injective on words below 2^64 (portableBytes_injective). Exhaustive search over all datum and form permutations attains a least structural key (canonicalKey_attained), and for well-formed regimes with duplicate-free collections the keys, and under the word bounds their byte encodings, are equal exactly when the regimes are isomorphic (canonicalKey_classification, canonicalBytes_classification).

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 5
- distinct cited Lean declarations covered by a current replay receipt: 5
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

The abstract key_classification needs an in-orbit, orbit-invariant choice; the concrete search results assume no orbit oracle but cover the Lean search only, and refinement of the optimized Python and Rust programs remains a separate engineering obligation, checked by finite agreement on 1,436 labelled regimes.

## Source status

paper.md section 10 canonicalization (ledger WDP-P000-022); CanonicalMinimizer.lean and companion PaperCanonical, PaperWire, PaperSearch .lean

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/Imported/GenesisDerivation/CanonicalMinimizer.lean`

- file: [lean4/Imported/GenesisDerivation/CanonicalMinimizer.lean](../../../../../../lean4/Imported/GenesisDerivation/CanonicalMinimizer.lean)
- sha256 (`bytes`): `4aa4d47ae035936d4c81f43c745727c3889123bbde9d20f003ec97804ff4fb88`
- cited in: node.lean, record TFQ-0459
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json) (module `Imported.GenesisDerivation.CanonicalMinimizer`): recorded sha256 `4aa4d47ae035936d4c81f43c745727c3889123bbde9d20f003ec97804ff4fb88` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/GenesisDerivation/CanonicalMinimizer.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `key_classification` | yes | yes | yes | Quot.sound | `#print axioms key_classification` |

- counts toward the grade: yes

### Lean: `lean4/Imported/GenesisDerivation/PaperCanonical.lean`

- file: [lean4/Imported/GenesisDerivation/PaperCanonical.lean](../../../../../../lean4/Imported/GenesisDerivation/PaperCanonical.lean)
- sha256 (`bytes`): `2cec96db5feb25ecb01ea4cda0d69bb573efdd8751120238ed3fd8c6b668f43a`
- cited in: node.lean, record TFQ-0459
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json) (module `Imported.GenesisDerivation.PaperCanonical`): recorded sha256 `2cec96db5feb25ecb01ea4cda0d69bb573efdd8751120238ed3fd8c6b668f43a` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/GenesisDerivation/PaperCanonical.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `serializedRelabel_sound` | yes | yes | yes | Quot.sound, propext | `#print axioms serializedRelabel_sound` |

- counts toward the grade: yes

### Lean: `lean4/Imported/GenesisDerivation/PaperSearch.lean`

- file: [lean4/Imported/GenesisDerivation/PaperSearch.lean](../../../../../../lean4/Imported/GenesisDerivation/PaperSearch.lean)
- sha256 (`bytes`): `9e86b6c3cc93f70fb0ad80dca38a8aefb1f61a8be21793964bed4299da5f5083`
- cited in: node.lean, record TFQ-0459
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json) (module `Imported.GenesisDerivation.PaperSearch`): recorded sha256 `9e86b6c3cc93f70fb0ad80dca38a8aefb1f61a8be21793964bed4299da5f5083` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/GenesisDerivation/PaperSearch.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `canonicalBytes_classification` | yes | yes | yes | Quot.sound, propext | `#print axioms canonicalBytes_classification` |
| `canonicalKey_attained` | yes | yes | yes | Quot.sound, propext | `#print axioms canonicalKey_attained` |

- counts toward the grade: yes

### Lean: `lean4/Imported/GenesisDerivation/PaperWire.lean`

- file: [lean4/Imported/GenesisDerivation/PaperWire.lean](../../../../../../lean4/Imported/GenesisDerivation/PaperWire.lean)
- sha256 (`bytes`): `3b07996011e2714b5eaf903a35322ac442e55331b0e17cd9ce55a07ef3ff437e`
- cited in: node.lean, record TFQ-0459
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json) (module `Imported.GenesisDerivation.PaperWire`): recorded sha256 `3b07996011e2714b5eaf903a35322ac442e55331b0e17cd9ce55a07ef3ff437e` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/GenesisDerivation/PaperWire.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `portableBytes_injective` | yes | yes | yes | Quot.sound, propext | `#print axioms portableBytes_injective` |

- counts toward the grade: yes

### Rust: `atlas/finite_obstruction_calculus/genesis/code/rust/src/canonical.rs`

- file: `atlas/finite_obstruction_calculus/genesis/code/rust/src/canonical.rs`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.rust, record TFQ-0459
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/genesis/code/portable_key.py`

- file: `atlas/finite_obstruction_calculus/genesis/code/portable_key.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0459
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/genesis/code/fixtures/historical_claim_ledger.md`

- file: `atlas/finite_obstruction_calculus/genesis/code/fixtures/historical_claim_ledger.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/genesis/paper.md`

- file: `atlas/finite_obstruction_calculus/genesis/paper.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/02_genesis/tfq_0459_canonical_key_classification.md`

- file: [dag/derivations/02_genesis/tfq_0459_canonical_key_classification.md](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0459_canonical_key_classification.md)
- sha256 (`lf-normalised`): `595b24483c0e0880c5e04ff2c5520c9fc1ed8c2a39dad0bdccebc5c16b4a4c5f`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0459
- counts toward the grade: no

## Routes

Incoming (1):

- `PGW-R-CANONICAL-KEY-CLASSIFICATION` `DERIVED_LEAN`: [PGW-REGIME-ISOMORPHISM-UNORDERED-PAIRS](PGW-REGIME-ISOMORPHISM-UNORDERED-PAIRS.md) (DEFINITION)

Outgoing (0):


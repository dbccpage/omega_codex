# Normal-form package tooling

Milestone m6 receipts the package around the contract triples: catalog code, domain checkers, golden schemas, fixtures, SQL, diagrams that are not a contract triple, the tower parser, and the small result helpers. Ninety-six inventory paths are recorded. No file in that list has a top-level proof_obligations declaration. This milestone adds no node and no ledger row. No Lean module is built on this branch. The id block OWE-7600 through OWE-7649 was empty before this milestone and stays empty. Spine bands B-INTAKE, B-GEO, and B-PHYS receive no assignment from this milestone. The nodes stay off rungs R1 through R7 because no node is added.

No claim was added on this branch, so no ledger row carries the sentence that a result existing only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4. The comparison base is b5b912bc70c2239dc96226c8404f0730475d2ff4.

Python sources are receipted and were not copied into this repo.

The fermion-sign file normal_forms/bqnf/bqnf_fsign_contract.yaml is a schema copy of nf.physics.bqnf_fsign. That contract was read in m4 and has no proof_obligations key, so this copy does not allocate an id. src.physics.bqnf_fsign_wiki_formal_statement stays a wording note on the m4 rows and is not a node.

loss_ledgers.md is a schema note for an append-only loss record. The evidence loss-ledger contract has an empty proof_obligations list, recorded in m5, so the note does not allocate an id.

ir_kernel.py is an adapter for the witness micro-kernel. ir_subsumption.py is an adapter for a refinement order over contracts already recorded in m1 through m5. bqnf_repair.py, bqnf_extrema.py, and domain/bqnf_validator.py are adapters for boundary-quotient repair already recorded in m5. schema_totality.py is an adapter for schema totality already recorded in m5. Naming those checks again would restate obligations that already have ids. The golden definitions and the standard profile are schemas for the four-pillar profile. The contract schema types a proof_obligations list and does not declare an entry. The tower parser and the result helpers are adapters.

DER-47, DER-55, DER-155, DER-192, and TFQ-0546 are neighbours. None of these receipt rows names them.

Each receipt node id is none. The reason is that the file is a schema, a diagram, a fixture, or an adapter.

The Rust check is code/rust/checks/checks_g03/tests/test_snf_retirement_m6.rs.

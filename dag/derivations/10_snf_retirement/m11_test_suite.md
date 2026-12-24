# Source tests

Milestone m11 receipts the thirteen pinned test paths. They are witnesses of claims owned by earlier milestones, not a second set of claims. This milestone adds no node and no ledger row. This milestone builds no Lean module. The comparison base is 2d0b4ca302e5de4a207d7a393d41955a83eb9a82.

Python tests are receipted and were not copied into this repo. This repo does not run Python.

A test that is smoke, import wiring, or a forum check with no obligation in m1 through m10 has node id none. Every other receipt names the node whose claim the test exercises.

Bands B-INTAKE, B-GEO, and B-PHYS receive no assignment from this milestone. The nodes stay off rungs R1 through R7.

DER-47, DER-55, DER-155, DER-192, and TFQ-0546 are neighbours. None of these receipt rows names them.

The wiring file exercises sequential associativity, severity-join commutativity, loss-chain accumulation, fail-closed short-circuit, and a certification flag that stays false. Those nodes are OWE-7604, OWE-7605, OWE-7606, OWE-7607, and OWE-7608.

The kernel file and the pipeline file exercise a support-size refusal, a subsingleton refusal, an irreflexive self-pair refusal, an obstructed collision, and the same certification flag. Those nodes are OWE-7322, OWE-7110, OWE-7109, OWE-7108, and OWE-7608.

The lowering file and the subsumption file exercise that certification flag on OWE-7608. Their other trials are adapter checks and do not add an id.

The relational file and the multi-hop file exercise 3NF synthesis on OWE-7002 and BCNF leaves on OWE-7006. The multi-hop streaming repair trials also sit on OWE-7326.

The catalog file exercises the hygiene scan on OWE-7305, the repeated-group split on OWE-7000, the project-join screen on OWE-7004, the zero-gap terminal on OWE-7320, and the repair route on OWE-7326. It names a legacy token. This note does not copy that token.

Import wiring, the forum check, the relation-scope smoke, the quantile smoke, and the scalar-equality smoke stay at none.

| Path | Node |
| --- | --- |
| ../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_ai_rag_mcp_pipeline.py | OWE-7322, OWE-7110, OWE-7109, OWE-7108, OWE-7608 |
| ../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_import_flow.py | none |
| ../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_ir_kernel.py | OWE-7322, OWE-7110, OWE-7109, OWE-7108, OWE-7608 |
| ../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_ir_lowering.py | OWE-7608 |
| ../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_ir_subsumption.py | OWE-7608 |
| ../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_ir_wiring.py | OWE-7604, OWE-7605, OWE-7606, OWE-7607, OWE-7608 |
| ../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_lowering_scalar_semantics.py | none |
| ../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_multi_hop_composition.py | OWE-7002, OWE-7006, OWE-7326 |
| ../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_normal_forms.py | OWE-7305, OWE-7000, OWE-7004, OWE-7320, OWE-7326 |
| ../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_quantile_boundaries.py | none |
| ../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_relational_properties.py | OWE-7002, OWE-7006 |
| tests/test_research_forum.py | none |
| ../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_streaming_correctness.py | none |

The Rust check is code/rust/checks/checks_g03/tests/test_snf_retirement_m11.rs.

# Classical relational contracts

Milestone m1 records the open obligations of the nf.classical family. Each node is OWED with status OPEN_PROOF_OBLIGATION. This milestone builds no Lean module. The nodes sit on band B-INTAKE and take the simplex normal forms intake admission snf_retirement_intake_2026_11_17 from OWE-7999. They stay off rungs R1 through R7.

| Node | Contract | Obligation |
| --- | --- | --- |
| OWE-7000 | nf.classical.1nf | 1nf.set_semantics_and_domain_admissibility |
| OWE-7001 | nf.classical.2nf | 2nf.partial_dependency_elimination |
| OWE-7002 | nf.classical.3nf | 3nf.zaniolo_membership |
| OWE-7003 | nf.classical.4nf | 4nf.fagin_multivalued_dependency_theorem |
| OWE-7004 | nf.classical.5nf | 5nf.fagin_project_join_theorem |
| OWE-7005 | nf.classical.6nf | 6nf.trivial_jd_characterization |
| OWE-7006 | nf.classical.bcnf | bcnf.functional_dependency_superkey_condition |
| OWE-7007 | nf.classical.dknf | dknf.fagin_ultimate_normal_form |
| OWE-7008 | nf.classical.eknf | eknf.subsumption_of_3nf |
| OWE-7009 | nf.classical.etnf | etnf.between_4nf_and_5nf |
| OWE-7010 | nf.classical.nf2 | nf2.nest_unnest_algebraic_isomorphism |

The yaml `ref` field of each obligation is not copied into the node statements. A statement records the contract name, the obligation id, the declared status, and the yaml statement text.

The ETNF obligation text in the node uses the verb establish. The source sentence was paraphrased because it used a claim-hygiene verb. The receipt for the etnf yaml records that paraphrase. The wording notes src.classical.etnf_inclusion_verb and src.classical.wiki_native_implemented are not nodes.

0NF, RFNF, and SKNF do not pin an open obligation. Their receipt rows use node id none.

The Rust check is code/rust/checks/checks_g03/tests/test_snf_retirement_m1.rs.

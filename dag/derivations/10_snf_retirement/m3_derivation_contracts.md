# Derivation contracts

Milestone m3 records the open obligations of the nf.derivation family, including the measure obligations whose contract file is in this family. Each node is OWED with status OPEN_PROOF_OBLIGATION. No Lean module is built on this branch. The nodes sit on band B-INTAKE and take the recovered-claim admission from OWE-3000. They stay off rungs R1 through R7.

A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.

| Node | Contract | Obligation |
| --- | --- | --- |
| OWE-7100 | nf.derivation.aonf | aonf.two_rule_at_an_active_obstruction |
| OWE-7101 | nf.derivation.aonf | aonf.proposal_is_not_execution |
| OWE-7102 | nf.derivation.aonf | aonf.extension_resolves |
| OWE-7103 | nf.derivation.aonf | aonf.refusal_inert_terminal_absorbing |
| OWE-7104 | nf.derivation.aonf | aonf.station_order_is_supplied_not_derived |
| OWE-7105 | nf.derivation.apnf | apnf.indist_equivalence_theorem |
| OWE-7106 | nf.derivation.apnf | apnf.minimal_countermodel_exhaustion |
| OWE-7107 | nf.derivation.obnf | obnf.identification_always_collides |
| OWE-7108 | nf.derivation.obnf | obnf.collision_becomes_obstruction_under_irreflexivity |
| OWE-7109 | nf.derivation.pdnf | pdnf.irreflexivity_forces_distinctness |
| OWE-7110 | nf.derivation.pdnf | pdnf.no_witness_on_subsingleton |
| OWE-7111 | nf.derivation.pdnf | pdnf.two_element_realization_classification |
| OWE-7112 | nf.derivation.pdnf | pdnf.horn_axiom_lattice_classification |
| OWE-7113 | nf.derivation.pdnf | pdnf.morphism_class_initiality |
| OWE-7114 | nf.derivation.pdnf | pdnf.proof_relevant_witness_types |
| OWE-7115 | nf.derivation.rpnf | rpnf.replay_is_deterministic |
| OWE-7116 | nf.derivation.rpnf | rpnf.presentation_is_not_admission |
| OWE-7117 | nf.derivation.rpnf | rpnf.reading_of_admission_unresolved |
| OWE-7118 | nf.derivation.scnf | scnf.first_separation_costs_two_items |
| OWE-7119 | nf.derivation.scnf | scnf.item_count_measure_admits_tied_minimizers |
| OWE-7120 | nf.derivation.scnf | scnf.lexicographic_measure_is_unique_up_to_isomorphism |
| OWE-7121 | nf.derivation.scnf | scnf.measures_are_declared_not_derived |
| OWE-7122 | nf.derivation.sernf | sernf.split_retraction_identity |

Each yaml item has status, ref, and section, and no statement field. The node statement records those three fields. The declaration does not discharge the obligation.

Isomorphism Gauge Normal Form, Integer Ray Normal Form, and Lawful Skeletal Filtration Normal Form do not pin an open obligation. Their yaml has no proof_obligations key. Their receipt rows use node id none.

A contract file that declares several obligations lists every node id on its receipt row.

src.derivation.plan_01_wdp_obnf and src.derivation.plan_02_subsumption cite paths outside this inventory. They are not nodes in this milestone. The corpus receipt records them later.

The Rust check is code/rust/checks/checks_g03/tests/test_snf_retirement_m3.rs.

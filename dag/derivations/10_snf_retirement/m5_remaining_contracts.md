# Remaining contract families

Milestone m5 records the open obligations of the remaining contract families. Each node is OWED with status OPEN_PROOF_OBLIGATION. No Lean module is built on this branch. The nodes sit on band B-INTAKE and take the recovered-claim admission from OWE-3000. They stay off rungs R1 through R7.

A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.

Rational-quotient files link to OWE-3540. Sign-switching files link to OWE-3541. This milestone leaves those nodes as they stand.

The cochain family, nf.cochain.dhnf, has no proof_obligations key. It contributes no coboundary obligation, so band B-GEO receives no assignment from this milestone. Every new node is on B-INTAKE.

The AINF contract has an empty proof_obligations list. Its family token stays in the receipt path column and is omitted from titles, statements, and this note.

| Node | Contract | Obligation |
| --- | --- | --- |
| OWE-7300 | nf.coda.gbqnf | gbqnf.stokes_nilpotence_identity |
| OWE-7301 | nf.coda.gbqnf | gbqnf.coboundary_repair_soundness |
| OWE-7302 | nf.mssn.bqnf | mssn.bqnf.nilpotence |
| OWE-7303 | nf.mssn.bqnf | mssn.bqnf.exactness_solvability |
| OWE-7304 | nf.mssn.bqnf | mssn.bqnf.receipt_unverified_firewall |
| OWE-7305 | nf.coda.eqnf | eqnf.claim_hygiene_invariant |
| OWE-7306 | nf.security.efnf | efnf.permission_soundness_precondition |
| OWE-7307 | nf.security.efnf | efnf.typed_commutation_square |
| OWE-7308 | nf.operational.schema-totality | sql_totality.semantic_nf4_nf5_nf6 |
| OWE-7309 | nf.coda.tsnf | tsnf.boundary_nilpotence_identity |
| OWE-7310 | nf.coda.tsnf | tsnf.euler_poincare_invariance |
| OWE-7311 | nf.ai.ascnf | ascnf.sheaf_gluing_exactness |
| OWE-7312 | nf.fsp.bssnf | bssnf.holonomy_soundness |
| OWE-7313 | nf.fsp.micnf | micnf.involution_cancellation_soundness |
| OWE-7314 | nf.mssn.mssnf | mssn.split_extension_retraction |
| OWE-7315 | nf.mssn.mssnf | mssn.rent_rule_diagonal_avoidance |
| OWE-7316 | nf.mssn.mssnf | mssn.syntactic_firewall_soundness |
| OWE-7317 | nf.mssn.mssnf | mssn.radical_void_container_refusal |
| OWE-7318 | nf.motion.horizon_emission | henf.exterior_authority_soundness |
| OWE-7319 | nf.motion.locality_lrb | lrbnf.finite_locality_bound |
| OWE-7320 | nf.runtime.zfnf | zfnf.zero_float_optimality |
| OWE-7321 | nf.experimental.7nf | (no id field) |
| OWE-7322 | nf.wdp.wdnf | wdnf.support_size_floor |
| OWE-7323 | nf.pfp.pfnf | pfnf.base_retraction_invariance |
| OWE-7324 | nf.bridge.wir_relvar | bridge.lossless_relvar_encoding |
| OWE-7325 | nf.change.bqnf | bqnf.boundary_exactness |
| OWE-7326 | nf.change.bqnf | bqnf.boundary_repair_soundness |

The declaration does not discharge the obligation. The node statement records the yaml fields in order, whitespace collapsed. OWE-7325 and OWE-7326 also name the index records bqnf.obligation.boundary_exactness and bqnf.obligation.boundary_repair_soundness. OWE-7321 records an entry with no id field.

Wording notes are not nodes. src.change.wiki_nonclaim_wording, src.change.bqnf_example_complexity, src.observation.eqnf_sources_disagree, src.representation.plan_completion_not_contract_proof, src.evidence.hodge_failure_wording, src.evidence.lnlf_treatise_reconstruction, src.evidence.llnf_treatise_reconstruction, src.evidence.tpnf_treatise_axes, src.evidence.trace_merkle_nonclaim, src.change.cdc_treatise_subject, src.evidence.provenance_nonclaim, src.change.mssn_treatise_subject, src.evidence.schema_totality_status, and src.evidence.efnf_leak_nonclaim stay on the receipt rows. Source wording rows that only index these files are recorded on the corpus receipt later.

The Rust check is code/rust/checks/checks_g03/tests/test_snf_retirement_m5.rs.

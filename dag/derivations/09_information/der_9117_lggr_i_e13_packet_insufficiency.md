# DER-9117 — LGGR Volume I E13: full-packet non-sufficiency

E13 full defect-packet non-sufficiency: the exact source triples 111 and 000 have equal signed delta, NGD, PGD, ZDR and EGD fields, while both local and global verdicts differ. All five source leaf statements and the published root are retained; four leaf proof terms and the root are reused verbatim after LF normalization. One finite proof is adapted constructively; the complete original leaf and its E12 quotient prerequisites are preserved and replayed historically. Full-packet/delta/kind bridges reuse current Omega delta_not_determine_local, delta_not_determine_global and kind_eq_iff_delta_eq; named-witness transport keeps both inequalities. Source and Omega no-factor theorems exclude any packet-to-Bool readout recovering either verdict on all eight traces. Sixteen active declarations are checked: fifteen axiom-free and one using only propext. Rust checks all 64 ordered pairs, the six diagnostic collisions, all eight Boolean readouts on the three legal packet values, and rejects malformed packets. The source theorem named local_pass_count is an individual Boolean-verdict claim, not a general list-count or empirical sufficiency theorem. Published papers remain unchanged; no LGGR deletion or complete publication migration is certified.

## Exact claim and proof reuse

| Source item | Retained result | Proof treatment |
|---|---|---|
| diagnostic_dashboard_zero_implies_defect_packet_eq | Diagnostic equality implies full packet equality | Exact source proof term on constructive E12 prerequisite |
| defect_packet_eq_does_not_imply_diagnostic_dashboard_zero | Equal packets can lie in different diagnostic classes | Exact statement; constructive finite proof; original replay retained |
| same_defect_packet_can_have_different_local_and_global_verdicts | 111/000 packet equality and both verdict inequalities | Exact source proof term |
| defect_packet_does_not_determine_local_pass_count | Existential equal-packet/different-local-verdict pair | Exact source proof term; no list-count strengthening |
| defect_packet_does_not_determine_global_verdict | Existential equal-packet/different-global-verdict pair | Exact source proof term |
| E13_defect_packet_non_sufficiency | Complete published conjunction | Exact root delegation |

For both named triples the packet is `(delta=0, NGD=false, PGD=false, ZDR=true, EGD=false)`. The local/global verdict pairs are `(true,true)` and `(false,false)`. The complete packet therefore loses absolute verdict information. The positive E12 direction is retained.

Current remote main `0fe1da579f0bb67baf650fe6ee79447f995c61bc` already supplies the delta non-sufficiency witnesses and kind/delta equivalence. This slice adds the full five-field packet bridge, invokes both existing existential proofs, and transports the exact source conjunction. Separate no-factor statements quantify over every function from the full packet type to Bool. They do not assume an empirical evaluator. Parent E12 PR #150 remains unmerged at `2418ed826693896a3dd5a7aec5ee8d50972e0b5c`.

## Executable correspondence

Rust independently calculates packets from Boolean triples. E12 supplies the existing diagnostic relation and reversed target enumeration. The existing finite factor engine rejects both absolute-verdict readouts on packet equality while accepting both on diagnostic equality. All 64 ordered pairs contain 26 packet-equal pairs and six ordered collisions with both verdicts different. All eight Boolean functions on the three legal packet values fail to recover either verdict. Packet admission exhausts 256 signed i8 values times 16 flag combinations and accepts exactly the three legal patterns.

The 81-row comparison covers eight complete packets, 64 pairs, eight readout decisions and the exact named witness. Actual Lean executes source and Omega definitions; 18 corrupted tables cover every packet field, both verdicts, both relation encodings, kind correspondence, readout decisions, identity and coverage. Sixteen false Lean variants check the original source claims, root conjunction, packet/delta and kind bridges, witness and all four no-factor conclusions. Compilation failure is evidence that these variants are rejected, not a theorem about arbitrary mutations.

## Evidence

- [Lean](../../../lean4/WitnessedDifference/LggrIPacketInsufficiency.lean), [receipt](der_9117/evidence/lean.json) and [full types and axioms](der_9117/evidence/theorem_types.txt).
- [Exact source custody](der_9117/evidence/source_custody.json), [historical proof replay](../../../lean4/DerivationSources/N09Information/Der9117/Evidence/LegacyProofAudit.lean) and [original axiom log](der_9117/evidence/legacy_proof_audit.txt).
- [Rust](../../../code/rust/math/information_theory/information/lggr_packet_insufficiency.rs), [mutation and custody checks](../../../code/rust/checks/checks_g09/tests/test_lggr_packet_insufficiency.rs), [fixture](der_9117/evidence/comparison.tsv) and [Lean oracle](../../../lean4/DerivationSources/N09Information/Der9117/Evidence/E13Oracle.lean).
- [Numerical execution](der_9117/evidence/numerical_execution.json), [validation](der_9117/evidence/validation.json), [author review](der_9117/evidence/author_review.md) and [gated receipt](../integration/verification/evidence/gated_execution_receipts/test_lggr_packet_insufficiency.json).
- [Atlas](../../../atlas/documentation/claims_and_dag/atlas.md), [claim ledger](../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9117), [DAG](../../derivation_dag.json) and [spine](../../codex_spine.json).

Historical replay includes the complete original E12 prerequisite proof terms. Two of six historical declarations use propext, Classical.choice and Quot.sound; four are axiom-free. The active 16 declarations use no Classical.choice or Quot.sound: fifteen are axiom-free and one uses propext.

No archive bytes or earlier receipts are edited. LGGR deletion remains disabled. Remote PR verification is separate from merging into main or completing the Volume I publication migration.

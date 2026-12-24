---
id: "DER-93"
code: "OMEGA-REGIME4-ADMISSION-ACYCLICITY"
title: "Regime4 Admission Acyclicity, Instance Retention, and No Encoded Two-Cycle"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "5_INTERNAL_METATHEORY"
lean_module: "AdmissionAcyclicity"
lean_file: "fm/lean/Derivations/Studies/AdmissionAcyclicity.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/admission_acyclicity_verification.json"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-06"
  - "DER-18"
children:
  - "DER-33"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_admission_acyclicity_mutations.rs"
ledger_rows:
  - "N18"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-93: Regime4 Admission Acyclicity, Instance Retention, and No Encoded Two-Cycle

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Carrier: the Omega admission kernel of `MinimalSeparation`. A `Regime4` is changed by an
`Item4` (`newDatum`, `newForm`, `newInst`) through the partial function `applyItem4`, and by a
list of items through `applyDelta4`. Write `mu = regime4Measure` (from `InternalMetatheory`).

In plain English: an accepted admission either leaves the regime exactly as it was or makes it
strictly larger in the measure; so accepted traces cannot go round a nontrivial loop, they never
delete an instance, and no faithful encoding of a two-state flip-flop fits inside them.

1. Keep or grow. If `applyItem4 r it = some s` then `s = r` or `mu r < mu s`; the same for
   `applyDelta4 r d = some s`.
2. Cycle collapse. If `applyDelta4 r fwd = some s` and `applyDelta4 s back = some r` then `s = r`.
   If `applyDelta4 r d = some r` then every prefix `d.take n` also ends at `r`.
3. No return for proper steps. With `ProperStep4 r s := exists it, applyItem4 r it = some s and s != r`,
   a proper step raises `mu` strictly and no nonempty chain of proper steps returns to its start.
4. Retention. An instance present in `r` is present after any accepted item or trace. Hence no
   trace takes `U0_4` to `U1_4`.
5. No encoded two-cycle. If `decode (encode x) = x` for all `x`, and `a != b`, there are no accepted
   traces `encode a -> encode b -> encode a`.

## §2. Derivation

Step 1 (one item). `applyItem4_keep_or_grow` splits on the item. `newDatum` and `newForm` raise
the measure (the lemmas `regime4Measure_newDatum_lt` and `regime4Measure_newForm_lt` of DER-18's
module are reused); `newInst` inserts with `insertNew4`, which is idempotent, so the regime is
either unchanged (instance already present) or gains one instance.

Step 2 (traces). `applyDelta4_keep_or_grow` is induction on the item list: the disjunction
`s = r or mu r < mu s` is closed under composition because `<` on `Nat` is transitive.

Step 3 (cycles). `applyDelta4_cycle_eq`: from `r -> s` we get `s = r` or `mu r < mu s`; from
`s -> r` we get `r = s` or `mu s < mu r`; the only consistent case is `s = r`.
`applyDelta4_return_prefix_fixed` applies the same argument to the split of a returning trace at
position `n`.

Step 4 (the strict law). `properStep4_measure_lt` reads the grow branch of Step 1 under `s != r`.
`properStep4_no_return : not (PlusStep ProperStep4 r r)` is the instance of
`InternalMetatheory.strict_measure_no_return` (DER-18) at `Step = ProperStep4`, `mu = regime4Measure`.

Step 5 (retention). `applyItem4_retains_instance` checks each item kind (none removes from
`insts`; the membership lemma `mem_insertNew4_iff` handles `newInst`); `applyDelta4_retains_instance`
is the induction. `no_admission_reversal4` then follows because `U0_4` holds an instance that
`U1_4` does not.

Step 6 (encodings). `no_encoded_two_cycle`: by `applyDelta4_cycle_eq`, `encode b = encode a`;
applying `decode` and the round-trip law gives `b = a`, against `a != b`.

Fixtures (FIXTURE). `newInst_present_identity`: re-admitting a present, well-typed instance
returns the same regime. `repeated_newInst_fixture`: on `U0_4`, admitting `(0,[0])` once or twice
is the identity, while admitting `(0,[1])` changes the regime. These show the keep branch is
inhabited, so "keep or grow" cannot be sharpened to "grow".

## §3. Lean Correspondence

Module `AdmissionAcyclicity` in `fm/lean/Derivations/Studies/AdmissionAcyclicity.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/admission_acyclicity_verification.json`: 12 theorems, axiom tally Quot.sound, propext: 8; propext: 4. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 12 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`applyItem4_keep_or_grow`, `applyDelta4_keep_or_grow`, `applyDelta4_cycle_eq`, `applyDelta4_return_prefix_fixed`, `properStep4_measure_lt`, `properStep4_no_return`, `applyItem4_retains_instance`, `applyDelta4_retains_instance`, `no_admission_reversal4`, `no_encoded_two_cycle`, `newInst_present_identity`, `repeated_newInst_fixture`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_admission_acyclicity_mutations.py`.

Rust counterpart: `code/rust/math/information_theory/succession/regime4_no_return.rs` is present in the working tree and names
DER-18 and DER-93 in its header (finite instances of the theorems above). It was written in the
same wave as this paper and was not run or checked here.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `M3_step_history_dynamics`.

Edges:

- from `OWE-01` (requires_admission): Uses Lean 4 core types, decide kernel evaluation, and propext/Quot.sound for Regime4 admission acyclicity.
- from `OWE-04` (requires_admission): Uses M3 step/history dynamics of applyItem4 and applyDelta4.
- from `DER-06` (derives): AdmissionAcyclicity imports MinimalSeparation (Regime4, Item4, applyItem4, applyDelta4, insertNew4, mem_insertNew4_iff, U0_4, U1_4).
- from `DER-18` (derives): properStep4_no_return instantiates strict_measure_no_return with regime4Measure; keep-or-grow reuses regime4Measure_newDatum_lt and regime4Measure_newForm_lt.
- to `DER-33` (extends_to): Since AdmissionReplay.replay_eq_applyDelta identifies WDP History replay with applyDelta4, the cycle collapse and instance retention apply to those histories; no Lean import links the two modules.

## §5. Source Provenance and Differences

Recorded in the node: 19L57G1@217130a, three units:
`research/g012_typed_translation/lean/NativeAdmission.lean`,
`research/native_bridge/lean/ResearchNativeBridge/Admission.lean`,
`research/local_reuse/lean/LocalReuse.lean`. The module header names the legacy theorems it
mirrors (`step_identity_or_weight_increases`, `trace_cycle_is_identity`,
`no_roundtrip_commuting_trace_cycle`, `stepE_keep_or_grow`, `admission_cycle`,
`replayE_retains_instance`, `no_admission_reversal`).

Status of the reconstruction: an analogue, not a port. The legacy sealed regime has a rule store
and six event kinds (including `supply`); Omega's `Regime4` has no rule field and `Item4` has
three kinds. The keep branch therefore comes only from re-admitting a present instance.

## §6. Limits and What Is Not Claimed

- The step rule is supplied (`M3_step_history_dynamics`, OWE-04). Nothing here derives that an
  admission happens; the statements are about traces that are given as accepted.
- The measure `regime4Measure` is the chosen one of `InternalMetatheory`. No minimum, no count of
  steps and no lower bound is claimed.
- `no_encoded_two_cycle` needs a left inverse of the encoding. It says nothing about encodings
  that are not injective.
- The out-edge to DER-33 is a reading: `AdmissionReplay.replay_eq_applyDelta` identifies WDP
  history replay with `applyDelta4`, but no Lean import links the two modules, so the transfer to
  WDP histories is not a theorem of this module.
- No physical reading (irreversibility, arrow of time) is made.

## §7. Discrepancies

None found between the DAG statement and the Lean source for the statements read.

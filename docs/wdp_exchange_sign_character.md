# Exchange sign character (19L57G1 admission_sign_shadow, ASS-01 to ASS-03)

Module: `lean4/WitnessedDifference/ExchangeSignCharacter.lean`, DAG node DER-330.
Receipt: `dag/derivations/01_pregenesis/lean_receipts/wdp_exchange_sign_character_verification.json` (31 theorems; 24 use no
axiom, 7 use `Quot.sound` and/or `propext` through `funext`, the structure extensionality
`ExchangeCharacter.ext` and `Nat` arithmetic of DER-174).
Mutations: `code/rust/checks/checks_g08/tests/test_exchange_sign_character_mutations.rs` (26 statement mutants that
must fail to compile; each mutated statement is also refuted inside the mutant by a named
counterexample, so a mutant cannot count as rejected only because a proof lost a variable,
and a witness that uses a placeholder is rejected). The suite is gated by
`OMEGA_TEST_LEAN_MUTATIONS=1` and skips without it, still exiting 0; its run is bound to
`docs/gated_execution_receipts/test_exchange_sign_character_mutations.json` (command,
environment, commit, Lean version, tests run and skipped, SHA-256 of the suite, the module
and its receipt), written by `code/rust/checks/checks_g07/src/bin/gated_execution.rs record`. The audit reads that
receipt and reports `MUTATION_EXECUTION_VERIFIED` only while the bound bytes are unchanged
and no test was skipped.
Finite check: `code/rust/checks/checks_g08/src/bin/check_exchange_sign_character.rs`, label FINITE_COMPUTATION, with
`code/rust/checks/checks_g08/tests/test_check_exchange_sign_character.rs`. It enumerates all maps on the two carriers
in Rust, independently of Lean.

Source: 19L57G1 at revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`, file
`research/admission_sign_shadow/lean/AdmissionSignShadow/Core.lean`. The claim registry of
2026-11-09 (`dag/derivations/integration/legacy_2026-11-09/claim_registry.json`) listed these
results as REFERENCE and INTEGRATE_DOC: entries `L57-research-00/two-history-character` and
`L57-research-00/conditional-sign`. Its correction note records that DER-02 states the C2
torsor but does not classify its characters and does not state that the laws allow the
trivial one.

## What the node says

The exchange group of DER-02 has exactly two characters with values in the polarities:
the trivial one and the sign. This holds as elements of the structure, not only pointwise:
every character equals one of the two (`character_eq_trivial_or_sign`, from
`character_classification` through `ExchangeCharacter.ext`, which uses `funext` and proof
irrelevance of the two law fields), the two differ (`trivial_ne_sign`), and so the type has
exactly two elements (`exactly_two_characters`). The character laws allow the trivial one, so they do not
produce the sign. The sign follows only when operational nontriviality (the exchange is
not sent to `positive`) is supplied. That supplied condition is the same as the
character being faithful, and the same as a point and its counterpart getting different
values relative to a basepoint. Relative labels come in exactly two (at most two by
`relative_label_classification`, two different ones by `falsePositive_isRelativeLabel`,
`falseNegative_isRelativeLabel` and `falsePositive_ne_falseNegative`), related by one global
negation. The value at one point fixes the label; the module states the case value
`positive` at `false`, and the other cases follow by global negation. On three points
every involution has a fixed point, so no free exchange of three points exists.

The two equivalences relate readings of one supplied character. They are not evidence
that nontriviality has been witnessed. On these carriers the classification uses only the
identity law, not multiplicativity. No theorem of the module uses the field
`multiplicative`, so "character" here should be read no stronger than "map sending `e` to
`positive`". It is a finite classification and not a derivation of the sign.

In one sentence: the involution supplies a two-way choice of sign, and nothing in its laws
chooses the nontrivial one.

## Correspondence with the source

| Source declaration | Here | Note |
|---|---|---|
| `HistoryClass`, `exchange`, `erasedEndpoint` | not restated | carrier is `Bool` with `counterpart` (DER-01) and the group `C2` (DER-02) |
| `histories_distinct`, `same_erased_endpoint` | left out | the two histories are `false`, `true`; the erased endpoint has no counterpart here |
| `exchange_involutive`, `exchange_has_no_fixed_point` | not restated | DER-01 `counterpart_involution`, `counterpart_ne` |
| `act`, `act_identity`, `act_composition`, `unique_transporter` | not restated | DER-02 `c2Act`, `c2Act_id`, `c2Act_mul`, `c2Act_transitive`, `c2Displacement_unique` |
| `Polarity`, `mul`, `neg`, `toInt`, `toInt_mul` | same | |
| `ExchangeCharacter` over `(Bool, xor)` | `ExchangeCharacter` over `(C2, c2Mul)` | same group, DER-02 presentation |
| `character_classification`, `trivial_and_sign_are_characters`, `character_laws_do_not_force_nontrivial` | same names | |
| `nontrivial_exchange_is_negative`, `nontrivial_character_unique`, `nontrivial_exchange_toInt` | same names | |
| (none) | `operational_nontrivial_iff_faithful` | new, through DER-02 `c2_faithful_injective` |
| `transporter`, `relativeValue` | `relativeValue` via `c2Displacement` | |
| `operational_nontrivial_iff_labels_separate`, `sign_exchange_relative`, `sign_global_basepoint_flip` | same names | |
| `IsRelativeLabel`, `forwardPositive`, `forwardNegative` | `IsRelativeLabel`, `falsePositive`, `falseNegative` | |
| (none) | `sign_relative_is_label` | new, one line |
| `relative_label_classification`, `relative_label_unique_after_basepoint`, `global_neg_preserves_relative` | same names | |
| (none) | `falsePositive_isRelativeLabel`, `falseNegative_isRelativeLabel`, `falsePositive_ne_falseNegative` | new: the two labels exist and differ |
| `ThreeHistory`, `rotateThree`, `three_cycle_is_not_involution`, `three_involution_has_fixed_point`, `no_free_three_involution` | same names | no module of the repository states these; LocalGlobalObstruction `rt07_carrier_fixed_point_insufficient_fin3` is about one map |
| `trivial_character_rejected` | not restated | same statement as `character_laws_do_not_force_nontrivial` |
| occurrence lists, `countToken`, calibrations, `conditional_mixing_separation` and the mixing readouts | left out | registry verdict REFERENCE (DER-86, DER-70, four imported inputs) |
| `TriplePresentation`, `extensionPositive`, `extensionNegative`, `tripleSquares`, `two_coordinates_do_not_determine_third` | left out | registry entry `no-free-three-involution` cites it as a coordinate countermodel; not needed for the sign |
| `ReportSection`, `ObserverFamily`, `NaturalChoice`, `AdapterKernel`, `adapter_yields_natural_choice`, `flip_family_has_no_natural_choice`, `report_section_does_not_determine_natural_choice`, `flip_family_has_no_adapter_kernel`, `empty_report_has_no_section`, `natural_choice_does_not_determine_report_section` | left out | registry entry `section-type-mismatch`, REFERENCE, near DER-15 |

Related node: DER-174 `character_is_index` states the additive form (characters of Z/N
with values in Z/N are the N index pairings). The module imports it and states the
correspondence at N = 2: `characterIndex` sends the trivial character to 0 and the sign to
1; it is a bijection onto the indices below 2 (`characterIndex_lt_two`,
`indexCharacter_characterIndex`, `characterIndex_indexCharacter`,
`characterIndex_injective`); index 1 is exactly operational nontriviality
(`characterIndex_eq_one_iff_nontrivial`); and every DER-174 character of Z/2 is the index
pairing of one exchange character (`der174_character_has_exchange_character`). This node
adds the multiplicative form on the DER-02 group, the conditional sign and the labels.

## What stays open

* A source inside the Codex for operational nontriviality, that is, a connector from an
  observation that does not already contain the character. This is the DAG node OWE-110
  (OPEN_PROOF_OBLIGATION, edge DER-330 -> OWE-110 `motivates_bridge`): DER-330 is a
  classification over supplied characters and does not require it, and nothing that
  supplies the sign, nontriviality, faithfulness or label separation as an input
  discharges it. The source tree keeps its end-to-end connector open (its ledger entry
  ASS-11; status BRIDGE_PRODUCERS_PROVED_END_TO_END_OPEN).
* The count, calibration and mixing statements of the same source file.
* A nontrivial double cover. The exchange is the deck symmetry of a two-sheeted cover;
  a cover that is not a product needs a base with loops (DER-15, DER-155, OWE-20).

Layer: formal distinction over declared two-element carriers. Nothing here is an
operational specification, a performed witnessing, or a statement about a physical
system, a fermion or an experiment.

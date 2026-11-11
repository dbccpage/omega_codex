# Exchange sign character (19L57G1 admission_sign_shadow, ASS-01 to ASS-03)

Module: `lean4/WitnessedDifference/ExchangeSignCharacter.lean`, DAG node DER-330.
Receipt: `docs/wdp_exchange_sign_character_verification.json` (15 theorems; none uses an
axiom).
Mutations: `tests/test_exchange_sign_character_mutations.py` (15 statement mutants that
must fail to compile; each mutated statement is also refuted inside the mutant by a named
counterexample, so a mutant cannot count as rejected only because a proof lost a variable).
Finite check: `scripts/check_exchange_sign_character.py`, label FINITE_COMPUTATION, with
`tests/test_check_exchange_sign_character.py`. It enumerates all maps on the two carriers
in Python, independently of Lean.

Source: 19L57G1 at revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`, file
`research/admission_sign_shadow/lean/AdmissionSignShadow/Core.lean`. The claim registry of
2026-11-09 (`research/integration/legacy_2026-11-09/claim_registry.json`) listed these
results as REFERENCE and INTEGRATE_DOC: entries `L57-research-00/two-history-character` and
`L57-research-00/conditional-sign`. Its correction note records that DER-02 states the C2
torsor but does not classify its characters and does not state that the laws allow the
trivial one.

## What the node says

The exchange group of DER-02 has exactly two characters with values in the polarities:
the trivial one and the sign. The character laws allow the trivial one, so they do not
produce the sign. The sign follows only when operational nontriviality (the exchange is
not sent to `positive`) is supplied. That supplied condition is the same as the
character being faithful, and the same as a point and its counterpart getting different
values relative to a basepoint. Relative labels come in exactly two, related by one global
negation, and a label is fixed only once a basepoint value is chosen.

The two equivalences relate readings of one supplied character. They are not evidence
that nontriviality has been witnessed. On these carriers the classification uses only the
identity law, not multiplicativity, so it is a finite classification and not a derivation
of the sign.

In one sentence: the involution supplies a two-way choice of sign, and nothing in its laws
chooses the nontrivial one.

## Correspondence with the source

| Source declaration | Here | Note |
|---|---|---|
| `HistoryClass`, `exchange`, `erasedEndpoint` | not restated | carrier is `Bool` with `counterpart` (DER-01) and the group `C2` (DER-02) |
| `exchange_involutive`, `exchange_has_no_fixed_point` | not restated | DER-02 `c2Act_mul`, `c2Act_free` |
| `act`, `act_identity`, `act_composition`, `unique_transporter` | not restated | DER-02 `c2Act`, `c2Act_mul`, `c2Displacement_unique` |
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
| `three_cycle_is_not_involution`, `three_involution_has_fixed_point` | not restated | LocalGlobalObstruction refuses a fixed-point-free involution on three points |
| occurrence lists, `countToken`, calibrations, `conditional_mixing_separation` and the mixing readouts | left out | registry verdict REFERENCE (DER-86, DER-70, four imported inputs) |

Related node: DER-174 `character_is_index` states the additive form (characters of Z/N
with values in Z/N are the N index pairings). At N = 2 that is the same count of two. This
node adds the multiplicative form on the DER-02 group, the conditional sign and the labels.

## What stays open

* A source inside the Codex for operational nontriviality, that is, a connector from an
  observation that does not already contain the character. The source tree keeps its
  end-to-end connector open (its ledger entry ASS-11; status
  BRIDGE_PRODUCERS_PROVED_END_TO_END_OPEN).
* The count, calibration and mixing statements of the same source file.
* A nontrivial double cover. The exchange is the deck symmetry of a two-sheeted cover;
  a cover that is not a product needs a base with loops (DER-15, DER-155, OWE-20).

Layer: formal distinction over declared two-element carriers. Nothing here is an
operational specification, a performed witnessing, or a statement about a physical
system, a fermion or an experiment.

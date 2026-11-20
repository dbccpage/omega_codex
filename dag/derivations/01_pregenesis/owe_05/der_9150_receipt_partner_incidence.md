# DER-9150 · Receipt-certified partners and incidence links

This slice takes the licensed receipt of the preceding slice and a supplied endpoint function. One claim concerns what is available at each site. The other concerns whether declared identifications between the sites can hold together.

## Sources and assumptions

The baseline is Omega Codex at `cf94669f1d6ac019bd984e549561d08acdf923de`. [DER-9148](der_9148_boundary_receipt.md) specifies exact receipt of a framed mark, and [FirstThings](../../../../lean4/WitnessedDifference/FirstThings.lean) gives the unordered occurrence of a two-ended carrier. The current [ReceiptAdmission](../../../../lean4/WitnessedDifference/ReceiptAdmission.lean) bridge supplies `Licensed`, unique Boolean fibers and preservation of the license under report complementation. [DER-9140](../../09_information/der_9140_incidence_identity.md) supplies the generated equivalence and completion criterion for links on incidence poles.

A certified pair consists of a carrier, framed bytes, receipt and report scopes, a Boolean report, a proof of the license, and an endpoint function whose report is its supplied Boolean argument. The endpoint function supplies data for both report values. The existential witnesses in the license suffice for propositional uniqueness. The construction here uses the supplied function to compute.

For a family of such sites, the index type and each carrier are supplied. An endpoint tag retains the site and its local endpoint. The proposed links are supplied on tagged endpoints. A filling interprets the tags as occupants, preserves the two distinct poles of every site, and makes each linked pair equal.

## Checked statements

- `report_injective` uses uniqueness within the report fibers. `endpoint_report` then gives the other inverse law for the supplied endpoint function. The partner is the endpoint of the opposite report, and `partner_report`, `partner_involutive`, `partner_free` and `partner_unique` give its report, involution law, absence of fixed points and uniqueness. The `ends` construction packages the partner and its single orbit in the existing `Unnamed.Ends` interface.
- `complement_partner` shows that simultaneously complementing the report and reversing its endpoint function preserves the same partner function pointwise. `complement_occurrence` identifies the induced pair with the previous unordered occurrence.
- `pole_of_endpoint` and `endpoint_of_pole` are the inverse laws between tagged endpoints and DER-9140 poles. `endpoints_locally_distinct` certifies distinct local ends.
- `endpoint_completion_iff_no_local_collapse` proves that a filling on tagged endpoints respecting every declared link and keeping each local pair distinct exists exactly when the generated equivalence of the transported links leaves every local pair distinct. The backward direction uses the DER-9140 completion pulled back along the endpoint-to-pole map.

Nine theorem statements have no axiom dependencies. The two complement theorems use `Quot.sound`. The completion equivalence uses `propext` and `Quot.sound`.

## Finite comparison

The [Rust test](../../../../code/rust/checks/checks_g07/tests/test_receipt_partner_incidence.rs) runs a Lean driver on three Boolean carriers. It checks both endpoints at each site for all eight report orientations. For each orientation it compares graph reachability among the transported poles with an independent search over all fillings using at most six occupant IDs. The compared link sets are the eight subsets of the three-link chain from DER-9140. The full chain `0⁻ = 1⁻ = 2⁻ = 0⁺` collapses the ends at site 0. Every proper subset has a filling. Six occupant IDs suffice for this comparison because there are six tags, so every equality pattern can use distinct IDs for its distinct classes.

The current check commands are

    lake build +WitnessedDifference.ReceiptPartnerIncidence:olean
    cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g07 --test test_receipt_partner_incidence

The generated equivalence concerns equality consequences of supplied links. Which sites and links an internal process can supply, and when two tags should be linked, remain open.

## Model review and adjudication

The Fable review identified the two-position result as a consequence of the supplied complete report, with exact receipt as an admission gate. The Sol design separated the existential fibers from the supplied executable section. The Sol adversary identified that local distinctness does not suffice for a single global Boolean readout or for partner descent through an arbitrary quotient. The checked theorem concerns locally distinct fillings of supplied links. It leaves both stronger conclusions unresolved.

| Review | Brief | Visible answer | Usage and custody |
| --- | --- | --- | --- |
| Claude Fable 5.2 | [Brief](evidence/der_9150/route-foundation-fable.prompt.md) | [Answer](evidence/der_9150/route-foundation-fable.answer.md) | [Receipt](evidence/der_9150/route-foundation-fable.json) |
| GPT-6.1 Sol design | [Brief](evidence/der_9150/route-wave1-sol-design.prompt.md) | [Answer](evidence/der_9150/route-wave1-sol-design.answer.md) | [Receipt](evidence/der_9150/route-wave1-sol-design.json) |
| GPT-6.1 Sol adversary | [Brief](evidence/der_9150/route-wave1-sol-adversary.prompt.md) | [Answer](evidence/der_9150/route-wave1-sol-adversary.answer.md) | [Receipt](evidence/der_9150/route-wave1-sol-adversary.json) |

The [Rust review client](../../../../code/rust/src/tools/first_things_review/main.rs) uses a [durable spend ledger](../../../../code/rust/src/tools/first_things_review/campaign.rs). The campaign separately caps Anthropic at $20 and OpenAI at $25. Mock tests cover reservations, interruption, usage bounds, and settlement. The campaign requests OpenAI's explicit cache mode without breakpoints, so its ordinary input-rate accounting does not assume a discount or pay for cache writes. Unexpected reported cache writes stop the campaign. Incomplete or empty answers are recorded for inspection and return a failure status. Model answers are advisory. The scoped Lean and Rust checks above carry the claim.

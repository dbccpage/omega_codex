# Manuscript intake and correction view

This is a readable preview of the proposed application front page, generated from the supplied manuscript and review records. It is not a deployed web form.

| Field | Captured value | Evidence state |
| --- | --- | --- |
| Title | A Complete and Unified Gauge Theory with Gravity on the Complex Hopf Fibration | Source stated, PDF p.1 |
| Subtitle | The Canonical Field Bundle, Beltrami Lagrangian, Spectral Geometry, and Particle Spectrum | Source stated, PDF p.1 |
| Author | Jennifer “Jenny” Lorraine Nielsen | Source stated, PDF p.1 |
| Affiliations | Center for Topological Physics, Lawrence, Kansas; University of Kansas, Lawrence, Kansas | Source stated; current affiliation not independently certified |
| Manuscript date | August 14, 2026 | Printed version date |
| Earlier preprints | November 2019; February 2023; March 2025 | Dates stated by this manuscript; earlier versions not independently identified |
| DOI / ORCID | Not verified | No exact-match identifier established by the limited lookup |
| Venue / status | No venue established; header says “Submission” | Acceptance and peer review not independently established |
| Original extent | 247 PDF pages | Checked against the preserved source |

**Something wrong? Propose a correction.** The application should offer this action beside each field, retain the original value, and request the proposed value and evidence. The [paper record](paper_intake.yaml) already contains open requests for identifiers and affiliation confirmation. These have not been sent to the author. The title page says University of Kansas; the intake does not infer Kansas State, a PhD completion date or academic standing.

## Capture and conversion status

All **247 pages** are represented in the page manifest, including the bibliography and appendices. Every page has an exact extraction range and hash, PDF dimensions, source-unit count and a link to the working conversion. The [original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf), [raw extraction](source_transcription.md), [working source edition](source_edition.md) and [transformation map](source_edition_map.json) remain separate.

**36 pages, pp.50–85, have restored prose and formula layout; 211 retain extraction layout.** This is a layout-work count, not the number of scientifically unreviewed pages. Final rendered-conversion acceptance remains open even for the restored pages. The manifest also preserves fourteen specific source-layout limitations, such as clipped formulas and overlapping table content.

## Reference status

| Measure | Current result |
| --- | --- |
| Printed bibliography entries | 265 |
| Indexed in-text citation occurrences | 439 |
| Resolved numbered targets, counting repeated uses | 720 |
| Recognized numbered targets without an entry | 0 |
| Bibliography entries without a detected numeric occurrence | 0 |
| Occurrences with unresolved question-mark placeholders | 4 |
| Entries with field-level metadata in this first YAML adapter | 3; the other 262 preserve raw text and prior catalog notes |
| All source identities, versions and claim support verified | No |

The four unresolved tokens are `[?,212]` and `[?]` on PDF p.161, and `[?]` and `[?,217–219]` on p.163. Their exact spans are in [the reference ledger](reference_ledger.yaml). Matching the remaining numbers does not resolve those question marks. Prose-only and other non-bracket attributions have not received an exhaustive pass.

The ledger preserves the printed errors in reference 94 while recording the publisher-checked correction separately: *Towards semi-trusses* belongs to **Revue Roumaine de Mathématiques Pures et Appliquées 63(2), 75–89 (2018)**. See the [targeted source audit](contact_citation_support.json) for the primary source and theorem-scope discussion. Other historical metadata findings remain linked to the owning catalog; this adapter does not claim a fresh independent verification of every entry.

Reusable [templates and acceptance rules](application_templates/README.md) define how another paper enters this process. The [verification receipt](paper_intake_verification_receipt.json) records the checks actually run. The [application-design retrospective](review_process_and_application_design.md) explains how these records fit the broader review workflow; the full manuscript audit remains open.

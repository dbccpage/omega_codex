# Bibliography and citation review

Scope: the supplied PDF, 233:31 through the end of p.247, plus bibliography-reference occurrences in the preceding text. All fifteen bibliography pages were visually inspected. The original PDF and raw transcription are unchanged. No new clipped bibliography content was observed; the extracted spelling, spacing, accents and line-break hyphenation still need editorial normalization in the final readable edition.

The catalog preserves 265 numbered entries across 560 source fragments. The citation index records 439 occurrences: 428 single-line numeric references, seven split references and four occurrences containing unresolved placeholders. These contain 720 resolved reference-number occurrences and reach every numbered entry. Three occurrences of the parameter interval [0,1] and 25 code indexes are explicitly excluded. This accounting does not certify that each citation supports its surrounding claim.

The subsequent mapping pass integrates the bibliography with separate record, citation-occurrence and annotation identities. In particular, an external-reference edge is not represented as a proved implication merely because its target exists. The existing 21 Lean modules and 352 recorded declarations are unchanged; Lean cannot establish bibliographic identity or experimental provenance from a supplied title.

## 1. Missing citation keys and edition control

**Source:** 161:27, 161:37, 163:4, 163:18.

Four source occurrences retain question marks: [?,212], [?], [?], and [?,217–219]. The two mixed occurrences still resolve their numbered references. The missing keys cannot be reconstructed reliably from nearby names or subject matter. The claims about chronology, delayed choice and reverse influence retain the substantive limits in the earlier gravity/measurement review; a replacement reference would not itself repair those inferences.

**Repair and price:** recover the intended sources and exact passages from the author's bibliography database, or state that the attribution is unsupported. Do not invent a likely citation. Specify the result being used, its experimental or mathematical setting, and the additional argument connecting it to the manuscript's claim.

The seven split references are preserved with exact fragments and character columns. The p.53–54 split crosses a page header, so concatenating every extracted line indiscriminately would corrupt it. Their reconstructed tokens appear in `bibliography_citations.json`; the original substrings remain available for review.

Seven pairs appear to identify the same work and edition: [3]/[54], [25]/[64], [31]/[65], [35]/[49], [133]/[193], [153]/[172], and [170]/[208]. Preserve all source numbers for this audit; a future edited bibliography may consolidate them with an explicit old-to-new map. The two Gilkey entries [139]/[237] specify different editions and must remain distinguishable. Repeated references are not independent supporting results.

## 2. Confirmed metadata corrections and restrained findings

| Source entry | Finding | Repair and remaining limit |
| --- | --- | --- |
| [51], 236:19–20 | The matching Hurwitz title, volume and pages are dated March 1922 by the publisher, rather than 1898. | Correct the year for this title or identify the intended earlier work. The algebraic application requires its own theorem and hypotheses. [Publisher record](https://link.springer.com/article/10.1007/BF01448439). |
| [90], 238:20–22 | This is a chapter in the Held-edited book, not an article in a journal volume 1. The supplied entry partly gives the correct book information already. | Use consistent chapter metadata. Trautman's publication list confirms vol. I, pp.287–308, Plenum, 1980. The direct chapter PDF timed out; this pass has not read the full chapter. [Author's publication list](https://trautman.fuw.edu.pl/publications/scientific-articles.html). |
| [94], 238:29–30 | The rendered manuscript gives the wrong journal, year and locator for *Towards semi-trusses*. | Correct to Revue Roumaine de Mathématiques Pures et Appliquées 63(2), 75–89 (2018). The [publisher PDF](https://imar.ro/journals/Revue_Mathematique/pdfs/2018/2/2.pdf) confirms these fields. Eq.(1.2) supports the heap construction, not intrinsic origin selection; see the [targeted audit](contact_citation_support.json). |
| [197], 243:40–42 | The entry conflates the Workman/PTEP 2022 review with 2024. | Choose the actual edition. The official 2024 citation is Navas et al., Physical Review D 110, 030001. Identify a dated table and uncertainty for each empirical input; the appended CODATA label is insufficient provenance. [PDG publication list](https://pdg.lbl.gov/2024/list_of_RPP_publications.html). |
| [254], 247:3–4 | The earlier primary-source check identifies the published article as PRL 136, 066301 (2026). | Distinguish the 2025 preprint from journal publication. Its optical-medium setting does not establish the manuscript's vacuum response. [Primary record](https://arxiv.org/abs/2508.12893v2). |
| [259], 247:14–15 | The identified paper's title is “Measurements of the quantum geometric tensor in solids.” | Repair the title and check the full remaining metadata against that edition. [Primary record](https://arxiv.org/abs/2412.17809). |
| [260], 247:16–17 | The author-institution record gives Science 388, 1050–1054 (2025), with a different author list. | Replace the inaccurate bibliographic fields from the primary record. No full experimental audit is claimed here. [Author publication record](https://physics.snu.ac.kr/en/boards/news?bbsidx=14706&md=v). |
| [263], 247:22–24 | The author list is incorrect. | The measurement is by X. Fan, T. G. Myers, B. A. D. Sukra and G. Gabrielse. Preserve the separate uncertainty and comparison corrections in the earlier review. [Primary paper](https://arxiv.org/abs/2209.13084v2). |

The last four corrections reuse the bounded primary-source work in `renormalization_predictions_pending_review.md`; those experiments were not re-audited in this catalog pass. Metadata repair alone does not change any numerical or physical verdict.

Two possible editorial concerns are deliberately **not** reported as established defects. Springer's [Crowell–Fox book page](https://link.springer.com/book/10.1007/978-1-4612-9935-6) identifies the title/authors and copyright 1963, so [151] is not rejected from an assumed reprint date. The [AMS page for Hua](https://bookstore.ams.org/mmono-6/) returned HTTP 403; this provides no basis for declaring [207]'s translation statement false.

## 3. The determinant citation needs the actual edition and erratum

**Source:** [171], 242:23–25; uses including 94:29, 109:25, 110:13–14, 119:10 and 121:5–6.

The [author-submitted arXiv record](https://arxiv.org/abs/hep-th/9212022) identifies the 1995 article and an erratum in the same journal volume at p.4549. The available preprint is hep-th/9212022v1. The earlier torus review found that its equation 4.17 is not the scalar determinant formula attributed to it by the manuscript. That comparison remains expressly limited to the preprint. The journal article and the erratum text have not been checked, so this review does not assert that their equation numbering or corrected formulas coincide with the preprint.

**Repair and price:** provide the actual cited equation, its operator and coefficient bundle, the zero-mode convention, the domain and the applicable erratum. Then derive the manuscript's sector determinant from those hypotheses. An identified bibliography item cannot supply the missing winding-sector/lens-quotient map, torsion-to-single-determinant step, or claimed coefficient cancellation. The earlier finite and Lean witnesses retain their stated scopes.

## 4. Unavailable material and annotations are not proof certificates

**Source:** [25], 235:3–7; [28], 235:12–13; [224], 245:25; [234], 246:3–4; [245], 246:25–27; [247–250], 246:30–37; [265], 247:27–29.

The printed entries [28], [234], [248] and [249] lack a stable identifier or retrievable edition. This is a reproducibility gap, not evidence that the works do not exist. The private communication [224] has not been independently verified; nobody was contacted. The title and supplied identifier of [247] do not certify a Navier–Stokes solution. Its use at 210:4 still needs the actual PDE, regularity, boundary/domain conditions and a valid projection back to the claimed physical equations.

The evaluative language attached to Nakahara [25] is distinct from mathematical support. A recommendation is opinion; “highly cited” needs a dated basis if retained as an empirical assertion. Neither establishes the manuscript's holonomy specialization. The descriptive contents of the textbook have not been checked in this pass.

The Sacasa-Céspedes item [245] **was located** in the earlier review. Its limited attribution to Nielsen is supported by the identified [primary preprint](https://arxiv.org/html/2508.00885v1). Do not label it nonexistent. That attribution still does not independently certify the proposed renormalization construction.

The earlier [Müntinga apparatus check](https://arxiv.org/pdf/1301.5883) supports identifying [250] with a drop-tower experiment. It does not make a freely falling arm's proper acceleration equal to g or make the capsule fall duration the relevant pulse-sequence interval. Keep the experimental identity separate from the proposed numerical substitution.

The full Barger report [265] and its added shock-shell description have not been verified. A secondary bibliography supplies the candidate locator [DTIC AD0600839](https://apps.dtic.mil/sti/pdfs/AD0600839.pdf), but the primary endpoint could not be opened. This is a discovery lead, not inspected primary evidence. A related cavitation result is not enough to support the confirmation claim at 219:9. **Price:** obtain the named report, identify the measured quantity and experimental conditions, and derive a testable link to the paper's holonomy/torsion assertion. Until then this is an unverified support claim, not a demonstrated contradiction or confirmation.

## 5. What this pass establishes and what remains

The machine-readable files preserve all entries, all detected numeric-reference occurrences, seven inspected splits, four unresolved placeholders, seven same-work candidate pairs and a distinct-edition pair. They bind the unchanged source and carry exact source substrings. The 560 removed suffixes form the contiguous printed manuscript-line sequence 7431–7990, including the line where volume 25 and suffix 7558 touch; the derived display does not delete an arbitrary year or volume.

Every numbered bibliography entry has a detected numeric reference. This says nothing about correctness, independence, completeness of non-bracket attributions, or whether a source proves the associated assertion. The index's containing-claim IDs are only co-location candidates; semantic claim-support edges still require examination. Unresolved placeholders and substantive bibliography annotations remain explicit obligations for the graph integration pass.

The mapping pass now assigns all 590 fragments in this region: 548 metadata-only fragments, twelve mixed metadata/annotation fragments and thirty layout/heading fragments. All 560 entry fragments retain their bibliography-record identities; the twelve mixed fragments also point to nine separate provisional annotation claims. All 439 citation occurrences have exact source-unit backreferences. The graph adds 265 bibliography-record nodes, 439 citation-occurrence nodes and nine annotation-claim nodes. Its 720 reference-number edges and nine annotation-location edges are explicitly non-inferential. Four unresolved-placeholder occurrences remain visible, and no containing-claim co-location candidate has been promoted to a semantic support edge.

The Sacasa-Céspedes introduction and reference 27 were checked again during mapping. They support the limited fact that the work discusses and cites Nielsen; they do not certify the claimed method transfer or either theory. The Barger discovery lead remains pending. The nine annotation assessments and their repair costs are in [bibliography_claims.md](bibliography_claims.md).

Next work: resolve the remaining semantic citation attachments and support claims; complete the earlier introductory/foundation and pp.56–65/86–95 fragment gaps; audit all semantic claim boundaries; finish the applicable formalization and fresh Rust dependency build; and produce the final readable source-faithful edition. The full goal remains incomplete.

## Targeted contact-reference continuation

References 73, 94 and 97 now have separate metadata and claim-support records in [contact_citation_support.json](contact_citation_support.json). Nine citation occurrences in the contact passages were checked; three later uses of reference 73 remain outside this pass. The earlier progress statements above describe their original checkpoint. This continuation neither certifies all citation support nor changes a mathematical verdict merely because a reference has been located.

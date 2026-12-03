# Review of Gemini Notebook's proposals

2026-11-02. Decision: retain the useful failure hypotheses and organize experiments;
do not bulk-append the report's labels or numerical fields as established science.
This is a scoped record audit and selected primary-source check, not a comprehensive
psychology, security, or cross-repository audit.

## What the dataset actually lacks

The [reproducible audit](catalogue_audit.json) covers only three imported JSONL files.
It separates named-record matches from mentions inside embedded documents. Its
declared aliases and sample locations make the search inspectable; a lexical match
is neither semantic completeness nor validation. It does not deduplicate by choosing
a winner, and it does not interpret repeated rows as independent evidence.

| Catalogue | Rows | Distinct UIDs | Extra occurrences of existing UIDs | UIDs with differing bodies |
|---|---:|---:|---:|---:|
| Cognitive exploits | 12,398 | 5,847 | 6,551 | 125 |
| Cognitive warfare | 395 | 133 | 262 | 1 |
| Cognitive science | 868 | 370 | 498 | 0 |

Differing bodies require review; they are not all proven errors. Some records carry
stable IDs with changed properties or edges; some semantically similar records have
different IDs. The audit's UID counts do not solve entity resolution. Edge targets
outside these three files are reported as external or unresolved **in this scope**,
not declared missing everywhere. Historical ratings and numeric completeness fields
lack a demonstrated calibration here and must not become measured probabilities.

The three named individual exploits are already present:

| Proposal | Existing locator in `basis_cognitive_exploits.jsonl` |
|---|---|
| Dunning-Kruger Weaponization | `cognitive_exploits:exploits:12`, first occurrence line 1579 |
| Emotional Granularity Reduction | `cognitive_exploits:exploits:20`, line 1581 |
| Procedural Legitimacy Theater | `cognitive_exploits:exploits:66`, line 1665 |

Defensive Exhaustion, Paranoia Induction, Metacognitive Overload and Expertise
Paradox also have named records, as does Curiosity Override. The four strategic
frameworks already have records at lines 2381–2384. Detection Theater, Bias Awareness,
the proposed missing categories and entity types, and the mathematical-vector labels
occur in embedded source documents under the audited aliases, even where no matching
standalone named record was found. See all 26 topics in the audit. In particular,
the imported document `exploits_missing_cognitive_exploits_and_strategies_md`
contains an earlier "missing" list. A historical recommendation is not evidence
that its entries remain absent now.

The actual additions needed are claim-level provenance, evidence status, explicit
mechanisms, competing explanations, calibrated measurements, and executable controls.
A new curated overlay should retain `(source hash, line, UID, body hash)` for every
variant and record selection/merger decisions. Imported rows remain historical inputs.

## Keep, narrow, or defer

| Proposal family | Disposition and usable research question |
|---|---|
| Overconfidence / Dunning-Kruger weaponization | Keep as a candidate confidence-calibration mechanism. Measure confidence against held-out performance and willingness to correct. The original study does not prove a universal inverse confidence–competence law, an induced-flattery attack, or a rigidity model. [Kruger and Dunning](https://pubmed.ncbi.nlm.nih.gov/10626367/) |
| Emotional granularity reduction | Keep as an unvalidated hypothesis with operational definitions and competing explanations. No emotional vector space, causal dimensional collapse, or diagnostic claim is supplied here. |
| Procedural legitimacy / detection theater | High engineering priority: distinguish a genuine check from an impressive-looking assertion that a check ran. Test forged attestations, mismatched targets and vacuous tests against actual replay and roles. A competent checklist can succeed. |
| Awareness, overload, exhaustion and expertise | Keep distinct mechanisms: finite resource depletion, recursive review without progress, overconfidence after training, and out-of-distribution template failure. Count real costs, missed errors and false alarms. Do not diagnose paranoia or infer attack intent from caution. |
| Reality testing / embodiment / helper / curiosity / analysis paralysis | Translate into source verification, action-feedback mismatch, dependency/authority asymmetry, untrusted information acquisition, and stopping-rule failures. These are proposed engineering translations, not demonstrated equivalences to human mechanisms. |
| New entity types | Represent human, software, institution and hybrid composition separately from process role. A recursive process is not automatically an actor; group membership, correspondence and authority must be supplied. |
| Priors, order and framing | Useful hypotheses if a specific model and observations are supplied. Bayesian prior sensitivity is not itself an attack. Order effects also have classical explanations; quantum probability models do not establish quantum brain dynamics. The [question-order study](https://pubmed.ncbi.nlm.nih.gov/24979797/) tests a particular probability-model prediction. |
| Kill chain and OODA | Use as optional indexing lenses for observations, interpretations, choices and actions. The summary borrows the [cyber kill chain](https://www.lockheedmartin.com/en-us/capabilities/cyber/cyber-kill-chain.html); the attachment supplies a different seven-stage sequence. Neither sequence is a validated universal causal law of cognition. Preserve their versioned identities. |
| Immune suppression / six-layer dominance | Descriptive taxonomies, not validated biological mechanisms or complete coverage. Replace "dominance" as an objective with measured failure, repair and retained capability. |
| IIT / Phi reduction | Defer consciousness claims. [IIT 4.0](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1011465) defines quantities for specified causal substrates and transition probabilities. No mapping, transition model, calculation, or validated relation to this catalogue is supplied. Ordinary graph fragmentation is not a measured Phi reduction. |

## Mathematical corrections required before use

1. **Adjunction is not an inverse or a reality test.** For ordered sets, include
   `{0,2}` in `{0,1,2}` with the right adjoint sending `1` to `0`. The adjunction
   holds, but `F(G(1)) = 0`, not `1`. An adjunction alone supplies no universal
   `FG ≅ identity`; the proposed local/global categories and functors also need definitions.
2. **Maxwell counting is not a cognitive DOF measurement.** For an unconstrained
   planar bar-joint framework whose rigid motions span three dimensions, rank-nullity
   gives `m - s = 2n - e - 3`, where `m` is the internal infinitesimal mechanism
   count and `s` the self-stress count. A negative index is not negative mobility.
   A generic planar K4 has `m=0`, `s=1`, index `-1`, and need not fail. Equality
   alone does not establish rigidity. Laman's minimal-rigidity criterion requires
   generic planar bar-joint assumptions and sparsity on every vertex subset of at
   least two vertices. It is not a theorem about belief density or confidence.
   [Calladine's paper](https://doi.org/10.1016/0020-7683(78)90052-5) explains exceptions
   to simple Maxwell counting through self-stress and mechanisms.
3. **Triangle agreement is not truth.** Three mutually coordinated false sources
   can agree. Any nondegenerate Euclidean triangle built from admissible side lengths
   has angle sum pi, including one built from fabricated measurements. Invalid side
   lengths may not define angles at all. Three nodes cannot guarantee arbitrary
   constraint consistency; our [three-way action conflict](../../../documentation/programme/research_core.md)
   already shows why pairwise compatibility is insufficient.
4. **A nonzero circulation is not automatically a conservation failure.** A
   nonconservative force field can do work around a closed path. No force, metric,
   energy account, units, or conserved cognitive quantity is defined in the report.
   "Rest Energy = 0," "zero-point energy," and VRAM metaphors do not measure
   informational progress or human grounding.
5. **No universal 61-bit simplex exists here.** Encoding precision, coordinate
   representation, domain and equivalences determine description length. General
   exact real coordinates need not have finite encodings. The proposed 0–1 Phi
   potential and bounded DOF/bit fields have no estimator or calibration.
6. **Mismatch is not automatically cohomology.** The imported obstruction note
   also calls unequal restrictions a cocycle. One needs a specified coefficient
   structure, cochains, differential, cocycle condition and quotient before asserting
   a nonzero cohomology class. This review does not endorse that inherited promotion.

Keep geometric models as separately owned hypotheses with a declared bridge to
observations. Use ordinary finite states, query predicates, source correspondence,
role policies and replay for the first executable tests. The existing scoped
Genesis results remain usable under their hypotheses; rejecting an unsupported
application does not invalidate them.

## Native owner and evidence boundary

Anomalon already has a cognitive-warfare binding gate and a disposition counter.
The [source pins](native_source_pins.json) identify exact inspected Git blobs at
`ec9130572e5887b0fad9cb716aab31b76c512b8d`. The gate explicitly has no authority
effect; its source checks declarations, canaries and baseline identities. The
counter already distinguishes row count, UID count, nested indicators and prose
claims. Reuse those owners instead of creating a second production gate here.
These two sources were inspected, not executed or exhaustively reviewed; runtime
integration, security and completeness are not certified in this pass.

# A checked public-media protocol with no collected articles

Two records of one protocol. The published comparison states what this folder claims. The preregistration states the locks that were written before collection. Each sentence applies to the record it came from. `AuthorityEffect` stays None. Zero articles were collected.

## The published comparison

The prepared public-media protocol has a checked configuration, a cohort cap of 100, and a minimum of two annotators. Zero articles were collected, and no annotations were produced.

Population, confounders, and historical outcome observations are not supplied. The historical causal thesis remains not established. A collection edition of the protocol is out of scope. The scheduled scorer counts and the prescribed self-score rows are separate manuscripts. They are not outcomes of this protocol.

[Institutional Darkening, §10](../../../../../experiments/007_institutional_darkening/paper.md) · [IDA-PR01 and IDA-H01](../../../../../experiments/007_institutional_darkening/paper_claim_ledger.md) · [Protocol](#ast-07-pre-registered-protocol) · [Validation record](../../../../../experiments/007_institutional_darkening/receipts/promotion/ast07.json)

### Supporting material

[Preregistered protocol](#ast-07-pre-registered-protocol) · [Configuration receipt](../../../../../experiments/007_institutional_darkening/receipts/promotion/ast07.json).

### Joint program review

The review records zero articles in AST-07. An estimate of prevalence needs the preregistered collection and independent annotations. A causal claim would also need a comparison design that addresses confounders. [Review and completion criteria](../../../../../experiments/006_cogops_research_sorting/ANA-006-COGOPS/TEMP/REVIEW.md#6-additional-research-with-completion-criteria)

## AST-07 pre-registered protocol

**Protocol ID:** `AST-07-PREREG-V1`
**Status:** `PREREGISTERED_NOT_COLLECTED` (`collected_articles = 0` enforced prior to collection)
**AuthorityEffect:** None.
`validate_ast07_preregistration` and `classify_ast07_public_identifiability` implement the protocol checks. [Rust source inventory](../../../../../experiments/007_institutional_darkening/receipts/promotion/rust_inputs.json) · [Executed protocol check](../../../../../experiments/007_institutional_darkening/receipts/promotion/ast07.json)

### 1. Purpose and research question

This pre-registration locks the observational coding rules, sample bounds, snapshot hashing requirements, negative controls, and **public-only identifiability boundary** before collecting any articles for an empirical follow-up (`AST-07`). No articles have been scraped, annotated, or analyzed (`collected_articles == 0`), and no historical or societal prevalence trend is advanced here.

The pilot tests only what **public text and linked archival snapshots** can distinguish from external observation—without inferring private reader beliefs, editorial intent, or an aggregate scalar "institutional dark-age" score.

### 2. Locked pre-registration parameters (`Ast07PreregistrationConfig`)

| Parameter | Locked Value | Enforced Invariant |
|---|---:|---|
| `protocol_id` | `"AST-07-PREREG-V1"` | Immutable version tag |
| `max_articles` | `100` | `1 <= max_articles <= 100` |
| `collected_articles` | `0` | Must be `0` before pre-registration sign-off |
| `immutable_snapshot_hashes_required` | `true` | Every sampled URL/article must retain a SHA-256 snapshot digest & timestamp |
| `min_annotators` | `2` | Dual independent coding with preserved disagreement logs (never silently averaged) |
| `allows_scalar_dark_age_score` | `false` | Multiple non-commensurable vector signals with explicit denominators only |
| `allows_intent_attribution_from_text` | `false` | Reader belief, deception intent, and non-public motives strictly excluded |

### 3. Public-only identifiability matrix (`classify_ast07_public_identifiability`)

Every recorded observation must respect the three-way separation enforced in code:

| Observation Class | Verdict | Required Public Signals / Confounders |
|---|---|---|
| `PubliclyIdentifiableCloneConsensus` | `PubliclySeparable` | Shared upstream citation ancestry root (`shared_citation_ancestry_root`) and cluster publication timestamp order (`cluster_timestamp_order`). Never scored as independent corroboration. |
| `PubliclyIdentifiableScopeInflation` | `PubliclySeparable` | Headline/abstract claimed domain (`headline_claimed_domain`) strictly broader than or disjoint from body cited evidence scope (`body_cited_evidence_scope`). |
| `PubliclyIdentifiableExplicitCorrection` | `PubliclySeparable` | Timestamped immutable snapshot diff (`immutable_snapshot_diff`) plus linked formal correction or retraction notice (`linked_correction_notice`). |
| `UnidentifiablePrivateWriteDenial` | `UnderdeterminedMustAbstain` | Confounded in public-only text with `UnidentifiablePrivateBudgetExhaustion`, `UnidentifiablePrivateStaleMemory`, and `PortAccessDenied`. Coder **must abstain** unless internal audit logs are disclosed on terms. |
| `UnidentifiablePrivateBudgetExhaustion` | `UnderdeterminedMustAbstain` | Confounded with `UnidentifiablePrivateWriteDenial`, `UnidentifiablePrivateStaleMemory`, and `PortAccessDenied`. |
| `UnidentifiablePrivateStaleMemory` | `UnderdeterminedMustAbstain` | Confounded with `UnidentifiablePrivateWriteDenial` and `UnidentifiablePrivateBudgetExhaustion`. |
| `UnidentifiableReaderBeliefOrIntent` | `ProhibitedOutOfScopeClaim` | Disallowed outside the protocol (`REJ-13`, `IDA-O10`, `IDA-T11`). |

### 4. Built-in negative controls and abstention discipline

Before any descriptive cohort summary may be reported once data collection is separately authorized:

1. **Mirrored wire-copy control:** Multiple syndicated outlets copying one upstream wire text must map to effective source count `1`, not `N`.
2. **Paywall / URL-drift missingness control:** Inaccessible or removed snapshots must be tagged `missing_interface_access`, never counted as verified agreement (`IDA-D03`).
3. **Unchanged text control:** An unmodified public article pair (e.g., `Darkened(M)` vs `Darkened(R)` without internal audit logs) must receive `UnderdeterminedMustAbstain`, never a fabricated attribution (`IDA-O08`).

### 5. Independent reproduction

```powershell
cargo test --offline --manifest-path code/cognitive_warfare/Cargo.toml --test institutional_dark_age test_ast05_rsi_bounds_ast07_prereg_and_multiturn_ci_cross_check
```

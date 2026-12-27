---
documentation_contract: education-documentation/v1
title: "Genesis Level 01: Datum admission"
kind: grammar-reference
level: 1
status: active
maturity: research
claim_status: source_scoped
authority_effect: "None"
source_revision: f1d56c010e6ba10a3b9418bd7cc5953c067250f2
---

# Level 01: Datum admission

AuthorityEffect: None. Teaching milestone; no identity with an S(n) stage or MSS index.

**Carrier:** Opaque tokens and their erased natural-number indices.

**Supplied assumptions:** Reading and duplicate-token convention are explicit.

**Statement:** Admitting a datum extends the token store when its token is fresh; erasure retains its index. Supply and admission are distinct. A different spelling can be merely a renaming only after the relevant renaming correspondence is supplied.

**Evidence:** SEALED DEFINITION AND THEOREMS. [Pinned source](https://github.com/dbccpage/19L57G1/blob/f1d56c010e6ba10a3b9418bd7cc5953c067250f2/lean4/Derivation/Erasure.lean). Source statements and recorded compilation are distinguished from fresh companion tests.

**Implementation or open obligation:** Preserve refusal and duplicate behavior in a source adapter.

See the current Genesis account (`primitives__genesis.md`, historical path, not in current tree), all-source crosswalk (`primitives__source_crosswalk.md`, historical path, not in current tree), selected families (`primitives__primitives__README.md`, historical path, not in current tree) and source-adapter history (`primitives___docs__genesis_research_and_level_engine_synthesis.md#2-executed-research-extension-genesis_primitivesresearch_extension`, historical path, not in current tree).

![Datum admission](../../images/gen/genesis_01_external_admission_datum.svg)

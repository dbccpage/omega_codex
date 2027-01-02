# 007: DAG Sprint 4 — S4.1: estate-wide derivation census (read-only)

*Correction pass (per the AMBER review of PR #2035): terminology repaired — what v1 called "unbound" measured absence of Markdown references and is renamed **unreferenced** throughout (script, JSON, this report); formal binding status is recorded as `UNVERIFIED_PENDING_S4_2` with a preliminary marker scan (measured: 0 claim-declaration markers, 0 bind markers in atlas Markdown); the instrument no longer swallows failures silently (a `failures` section records duplicates, malformed records, unreadable files and dangling endpoints — all zero at this pin); the claim figure is renamed to what it counts (matching Markdown table rows); the receipt now carries source revision, instrument hash and working-tree state; artifact citation checks every path field independently. **No census figure changed** under the corrections: 3,945 referenced / 857 unreferenced / 22 cited vs 23 orphaned folders / 1,223 table-row occurrences. The instrument was run twice against the same input and produced byte-identical output.*

**AuthorityEffect:** None.

**Pin:** main `2125cb2783e562b991592b7f721e6e21c87db5fc` (the PR #2028 merge).
**Instrument:** `dag/documentation/sprint4_census.py` (deterministic, stdlib only, read-only). **Data:** `dag/documentation/sprint4_census.json`.
**Scope:** S4.1 only, per the owner's adoption of the five rulings and Sprint 4 authorization (2027-01-01). Nothing in the estate was modified; this package adds the census instrument, its output, and this report under `dag/documentation/`.

## 1. What was measured

Every v2 DAG node (4,802) classified under the Plan v3.2 §8 classes, with the class rules stated mechanically so the census can be rerun and checked:

- **Referenced:** the node's ID string appears in at least one `atlas/**/*.md` file. A weak signal by design — a mention is not a binding.
- **Bound:** a paper claim binds the node under the §3 contract. This instrument does **not** measure binding: the receipt records `paper_claims_bound: null, binding_status: UNVERIFIED_PENDING_S4_2`, plus a preliminary marker scan (0 `<!-- claim:` and 0 `<!-- bind:` markers in atlas Markdown). Under the contract, unbound is therefore expected to be all 4,802 nodes (2,096 DERIVED) — but that is the S4.2 parser's measurement to make, not this census's assertion. Referenced, unreferenced and unbound are three different predicates and are never conflated here.
- **Deductive route participation:** the node sits on at least one deductive edge (`is_deductive`), as premise or conclusion. Participation in the DAG's routes is **not** use as evidence in an accepted paper claim — that is a binding property, unmeasured until S4.2.
- **Challenged:** the node carries a `discrepancy_record`, or is the target of a refutation/challenge edge kind.
- **Conditional:** the Sprint 2 interim definition — DERIVED with a deductive ancestor whose `status_detail` is `OPEN_PROOF_OBLIGATION`.
- **Orphaned artifact:** a top-level folder under `dag/derivations/` that no node's artifact paths (`path` / `receipt_path` / `file`) cite.
- **Unresolved paper claim:** a claim occurrence in an atlas `paper_claim_ledger.md`. All are unresolved: 0 are bound.

## 2. Results (all counts recomputed at the pin)

| Measure | Count |
| --- | ---: |
| Nodes / edges / deductive edges | 4,802 / 11,231 / 8,394 |
| Referenced by some atlas markdown | 3,945 |
| **Unreferenced (mentioned by no atlas markdown)** | **857** |
| Deductive route participants | 4,791 |
| Challenged | 1 (TFQ-0571 — the estate's sole `discrepancy_record`) |
| Conditional (interim definition) | 59 — reconciles exactly with Sprints 1–2 |
| DERIVED total | 2,096 — reconciles exactly with the Sprint 1 audit |
| **DERIVED and unreferenced** | **857** (every unreferenced node is DERIVED; every OWED/IMAGINED node is mentioned somewhere) |
| Derivation folders: total / cited / orphaned | 45 / 22 / **23** |
| Paper claim ledgers / matching table-row occurrences | 42 files / **1,223 table-row occurrences** (a preliminary count of matching Markdown table rows only — bullet, YAML and variant-format claims are not counted; the complete migration denominator is established by reconciliation in S4.3/S4.7) |

The DERIVED-unreferenced 857, grouped: by layer, `5_INTERNAL_METATHEORY` holds 636 and `6_OWED_BRIDGES` 151 — the unreferenced mass is concentrated in the internal-metatheory layer, not scattered. By spine, 815 of the 857 are UNADDRESSED (no spine assignment), which is the Sprint 2 P1 gap seen from the census side: the nodes papers don't mention are also the nodes the classification doesn't reach.

## 3. The orphaned folders (evidence with no node citing it)

23 of 45 top-level derivation folders are cited by no node, including whole areas: `02_genesis`, `02_genesis_original_open`, `04_authorization`, `05_mssn_sn`, `07_l1_emergence`, `09_finite_hilbert`, `11_finite_qm_dynamics`, `13_finite_qm_information`, `14_finite_gauge`, `16_finite_qm_structure`, `24_dressing_field`, `26_fsp`, `27_tensor_composition`, `28_majorana`, `36_foc035_observer_presheaf`, `tfqm`, and the `owe_*` folders (full list in the census JSON). "Orphaned" is a citation fact, not a value judgment: some of these are the TFQM-era corpus whose nodes live in the old `derivation_dag.json` rather than v2 — the census records the v2-citation state, and reconciliation of the two DAG generations is a later-stage question, not an S4.1 conclusion.

## 4. What this establishes and what it does not

**Established:** the estate-wide reference figures that Plan v3.2 left UNVERIFIED are now measured — 857 DERIVED nodes are mentioned by no paper at all. 1,223 matching table-row claim occurrences across 42 ledgers are counted as the preliminary migration denominator. Binding status is explicitly **not** established by this census (`UNVERIFIED_PENDING_S4_2`; preliminary marker scan found 0 declaration and 0 bind markers). The discovery problem the owner named — mathematics existing in the derivations that nobody can survey — has a map now: the census JSON's `derived_unreferenced_ids`, grouped above, is its first edition.

**Not established:** that any referenced node is *bound* (binding is unmeasured here, pending S4.2), that any unreferenced node is unimportant (the census measures citation, not value), or that the orphaned folders are dead (several are another DAG generation's home). Identifier mentions in generated atlas documents count as references under the stated rule; a stricter authored-prose-only variant is a one-line rule change in the instrument when a later stage wants it.

## 5. Next stages (authorized order)

S4.2 the declaration/binding parser; S4.3 the small connected PO-000 pilot package (owner ruling 3); S4.4 projection and generated ledgers; S4.5 the bidirectional index; S4.6 negative controls; S4.7 full PO-000 migration; S4.8 bridge retirement, only on demonstrated parity (owner ruling 4). Each stage lands as its own small PR.

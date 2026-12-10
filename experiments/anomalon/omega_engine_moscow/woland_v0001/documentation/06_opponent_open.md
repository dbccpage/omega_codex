# Opponent record

**Role: opponent**
**AuthorityEffect: None**

This file is the opponent record for all three teams. The load-bearing merge does not replace it. Nothing here grants authority, closes `RQ-WOL-04`, or promotes a candidate.

## Stage lists that stay separate

These four lists are not one scheduler.

1. Seven-act retinue. `005_oewoland/03_woland_7act_dialectic_bout_execution_pipeline.md` names Acts I–VII (Patriarchs' Ponds through Satan's Gate). The same tree keeps two further seven-row tables: the WOL-06 proposed renderer (Freeze through Seal and mine, different scene order) and the sprint-2 plan (Catalyst and Perception through Crystallization, with `COMPOSTED` / `PROMOTED` / `CRYSTALLIZED`). `woland_v0001/contracts.py` stores `ACTS` I–VII and does not use the label seven-act retinue. `woland_swarm/code/woland_swarm/woland_port.py` binds another seven ids (`intake` through `terminal_gate`) onto acts I–VII. `woland_swarm/README.md` says the seven-act retinue is not merged. `RQ-WOL-04` is OPEN. None of these tables is the seven-stage perimeter.
2. OEARS stage count. Not stated inside `005_oewoland`. The v0001 review calls OEARS a 7-stage stack and `WF_RESEARCH_PFP` an 8-stage loop, as separate stacks (`03_woland_research_providers_and_digestion.md`, `90_decomposition_and_recomposition_blueprint.md`). The swarm register records `oears_rip_papers` 7, `oears_code` 7, and `wf_research_pfp_packets` 8 as labels on an inherited replay. Those labels are not re-measured here.
3. Teamwork stage count. `005_oewoland` doc 13 does not state a teamwork stage count. It does quote a 9-stage research loop inside research mode. That 9 is not a teamwork count. The v0001 review treats Teamwork as its own coordinator. Doc 90 Cut C proposes parameterizing one scheduler with `7-act` vs `8-stage` vs `11-stage`. LOSS-007 in `woland_swarm/losing_ideas.md` records still other assignments, including Teamwork 11 and Teamwork 12, and says a single transition table was not established. The register note on `RQ-WOL-04` records `teamwork_panel` 22 and `stage_counts_merged` false. No count is selected.
4. Seven-stage perimeter. Only the swarm README gives this list: Intake, Local declarations, Proposed change, Independent check, Guard review, Continuation, Close. It is the check perimeter. `paper.md` says the Python package has no seven-stage walker. The seven acts are not this list.

Doc 90 recommends architecture Option 1 and still prints Option 2 and Option 3. Cut C's merged scheduler is the proposal `RQ-WOL-04` refuses to treat as done. Both remain on the page. `roadmap_v002_v010.md` calls the v001 base "one stage list" and, in the same opening, says the research-stack scheduler merge is not assigned. v008 drafts the five protocol seats as the only active call set and does not fix the other names. That draft is not a merge of the literary cast or the PFP gates into the seats.

## Identities that stay separate

1. Literary cast. From `005_oewoland/02_woland_retinue_casting_and_cognitive_operators.md` section 2: Woland, Koroviev/Fagotto, Behemoth/Begemot, Azazello, Hella, and Abadonna, with energies `E_terminal`, `E_nocebo`, `E_surprise`, `E_muscle`, `E_syntax`, and `E_falsifier`. Abadonna is the silent terminal falsifier of empty tautologies, vacuous proofs, and circular logic. The same file's section 1 is a different household list. `00_index.md` in that tree also names operators `DIVERGENT_PROPOSER` and `STRUCTURAL_CRITIC`, which the casting spec does not contain. v0001 states `hella.py` and `koroviev.py` and, without choosing, 26 personas, 22 active primary seats, 22 character operators, and 18 personas. Those counts are not seats.
2. PFP gate personas. v0001 doc 02 states `PFP-01-HELLA` through `PFP-22-RATSLAYER`. The index states 22 primary gates, 3 empirical gates, and 10 intergates. The same doc records a docstring that says 13 primary gates while `range(1, 23)` validates 22. Doc 90 records `PFP-07-THE-MASTER` versus `PFP-07-MASTER`. A gate id is not the literary name Hella and not the protocol seat Construct. `005_oewoland` does not state these gate ids.
3. Five protocol seats. `woland_v0001/grok.md` and `V001_REVIEW_PACKET.md` name Construct, Discriminate, Check, Critique, and Integrate as the v001 seats and do not identify them with the literary cast or the PFP gates. The Python tuple is `woland_swarm/code/woland_swarm/seats.py`. The 005 tree does not state these seats. The Lean files read in `lean4/` do not define them. `paper_claim_ledger.md` says no opened Lean theorem states the five seats.

## Code and prose that do not match, left unmatched

- README: `AuthorityEffect` is a single variant None. `wolandswarmcore.lean`: only `none`. `wolandswarmmachine.lean`: `none` and `kernelCertified`.
- README three-state budget ledger names `DispatchedInFlight`. `ledger.py` does not. It names `Reserved`, `PreflightRefused`, `OutcomeUnknown`, and `Settled`. Spend-0 refusal, held unknown outcome, and settled cost are what the module docstring supports. The extra names stay visible.
- README thin zero-math boundary names crates `woland_protocol` and `woland_core`. They are not files in the swarm tree. `paper.md` calls them `PROPOSED_NEW_ARTIFACT`.
- `0_asi` is a second Python package and a third Lean file. It is not the five-seat protocol.
- `file_coverage_ledger.md` and `file_inventory.tsv` are single source files about other paths. Covering the file is not verifying each external row.
- v0001 links that say `experiments/woland/` or `FILE_COVERAGE_LEDGER.md` are not rewritten to the on-disk names.
- `tests/test_wave1_woland.py` computes `REPO_ROOT` as `experiments/`. The same file spells `DECOMPOSITION_MANIFEST.yaml`; the on-disk file is `decomposition_manifest.yaml`. Both spellings stay as written.
- WOL-05 and the WOL-03 sink name four output files. WOL-06 also points at a five-file renderer bundle. `00_current_source_map.md` says the map does not show that those bundles are one contract. Left open.
- Rejected and still rejected: LOSS-001 (purity monotone with entropy), LOSS-004 (`CRYSTALLIZED` as promotion), LOSS-007 (one scheduler for the three research stacks).

`authorized_by` remains None on the swarm modules and `AuthorizedBy.none` in the Lean receipts. `V001_REVIEW_PACKET.md` does not support closure of `RQ-WOL-04` or `DX1`. This record does not add a promotion path.

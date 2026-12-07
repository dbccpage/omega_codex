# ANA-000, S(n), and MSS-N

<!-- markdownlint-configure-file { "MD013": false } -->

Read these two notes, in this order:

1. [ANA-000_QA.md](ANA-000_QA.md) — the pre-genesis design, Jeremy's testimony, and what a comparison can settle.
2. [SN_MSSN_QA.md](SN_MSSN_QA.md) — item cost, glyph count, towers, and the open relation between S(n) and MSS-N.

The next piece of work is the folding question at the end of the ANA-000 note.

## Starting commit

This reading set replaces the prompt archive that stood at `1bdb89977d6b9c05ac2942b101346630e58d1f88` (`experiments/0_u0_u1_genesis_results/atlas/archive/000_genesis`, 194 files). The rounds, seed prompts, pin copies, and model essays remain in Git history at that commit. A prompt filename there often held a full answer as well as a question.

`experiments/0_u0_u1_genesis_results/manifest.json` is a hash inventory of an older tree at revision `5b8cfc1c7e4c5e83e67ce776ede8eba0450ebcd4`. `source_catalog.yaml` is pinned at `inventory_revision: cadeedd63d167bf7d9f89e155c1ad06a801261f9`. Those lists record paths that existed at those revisions. They are not a list of files expected in this directory now.

## Canonical evidence

Executable proofs stay in their homes. This folder links them.

| Topic | Where to check it |
| --- | --- |
| `<>` supplies no carrier element | [Ch01_GroundAndDiff.lean](../../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) `bare_literal_no_carrier_element` |
| Sameness, nothingness, and inequality | same file: `noSameness_ne_local`, `sameness_does_not_entail_eq`, `distinct_results_can_count_as_nothing`, `unadmitted_input_comparable` |
| Item minimum `(2, 1)` on a supplied pair | [Ch02_FibersAndU1.lean](../../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean) `mu1`, `aritySum`, `mu2_unary_unique_R2L`; the two marks are `markedAlpha` and `markedOmega` (prompt names `U0` and `U1`) |
| Report collision | same file: `no_decoder_of_collision` |
| Stage, lift, tower, equal costs | [Ch03_SnMssnCapacity.lean](../../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) `Stage`, `WitnessTower`, `minimalLift_cost_unique`, `blind_tower_never_resolves` |
| A count that is not a spelling | same file: `zero_glyph_stage_resolves_bool_identity`, `rule1_elimination_nonvacuous` |
| Narrowed and open claims | [refuted_and_open_register.md](../../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md) Tables B, C, and E |
| Eight later integration prompts and their answers | [collection README](../../../README.md), folders `01_mark-and-reader` through `08_frozen-genesis` |

The manuscript and claim ledger live in [atlas/papers/000_genesis](../../../../../atlas/papers/000_genesis/README.md). Sibling notes [FINDINGS_AND_ROADMAP.md](../../../FINDINGS_AND_ROADMAP.md) and [NAMING_CONVENTION.md](../../../NAMING_CONVENTION.md) are proposals and inspections. Where they disagree with the Lean files above, the Lean files decide the formal claim.

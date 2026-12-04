Start with the named local atlas packet. Read its terms, negative witnesses and missing-evidence warnings. Follow a shared term through one or two dependency edges. For a source dossier such as TFQ-0514, also read its own header and cited proof. State the revision, exact source span, participants, permitted observations or operations, and the question you are trying to answer. Give a worked positive case and the closest case that breaks the proposed inference. Return the proof, replay, counterexample or unresolved term that a second reader can actually inspect. Preserve each participant’s own words if the question concerns an encounter.

## 8. Which part of a frozen Genesis result can be reused?

> **Packet DER-9304.** Select the second seed at H3V7N5QF pin `e38945d`. Locate a source via the pin inventory. Separate the observed two-renaming return on its concrete carrier from the proposed converse about carrying maps. Identify the direction established in the Omega account and the direction still owed. Give a classroom reader one example they can replay and a research reader the source span and return condition they would need for the stronger claim.

Return one row naming the pin, exact source path, statement, supplied terms, Omega result, and surviving objection. The historical teaching inventory uses a different pin. In the recovery register the second seed remains partial, and the freeze is still recorded. This exercise gives a template for carrying statements from another archived corpus without upgrading their evidence status. [Pin inventory guide](../004_genesis_ongoing/pins/e38945d/PIN_DELTA.md) · [Second-seed Omega account](../../../../dag/derivations/integration/h3_completion_2026-11-15/accounts/der_9304_second.md) · [Recovery by seed](../../../../dag/derivations/integration/h3_completion_2026-11-15/ARCHIVE_GATE.md) · [Historical teaching inventory](../../../../education/004_u1_genesis/foundations/genesis_ongoing.md)

## Material supplied to both readers

The guide is at 5f82485f643f6ed0be130d170f2d2ecac7887490. Repository excerpts below use 4b4a7047869b1e378c9a4c0eeb54175c83df56a5. Line ranges are one-based and inclusive. You may derive results from the supplied data. Distinguish your calculations from commands actually executed. Give your own answer; state any evidence still needed.

### Local atlas packet DER-9304

{
  "question": "DER-9304",
  "snapshot_revision": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
  "token_budget": 3000,
  "token_estimate_method": "max_words_x1.35_and_utf8_bytes_div4",
  "estimated_tokens_used": 1154,
  "budget_status": "COMPLETE_WITHIN_BUDGET",
  "included_result_cards": [
    {
      "result_id": "DER-9304",
      "claim_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
      "inclusion_reason": "exact_match (result_id)",
      "code": "H3-SECOND-CARRYING-CONVERSE",
      "title": "Carrying converse and one rename on the second carrier",
      "bucket": "DERIVED",
      "status_detail": "LEAN4_AND_RUST_VERIFIED",
      "effective_status": "ESTABLISHED",
      "verification_types": [
        "reported_by_source",
        "formally_checked",
        "rust_check_registered"
      ],
      "tripartite_classification": "PERFECTED",
      "human_reviewed": false,
      "statement": "On the second pin carrier, one rename does not return the start and two renames do, and the size is unchanged under the swap. On the concrete step, terms plus assertions minus the size of what is given equals 1, destroyed is 0, and the class count does not fall. The swap keeps that difference. Task: compare that one step with the size of what is given. Comparison class: the concrete state and its one added assertion. Cost: the size difference. Historical helper declarations are not restated one by one.",
      "holds_on": [
        "S0_lean_core_host"
      ],
      "defines_terms": [],
      "discharged_by": [],
      "inference_steps": [
        {
          "method": "lean4_constructive_derivation",
          "step_id": "step:DER-9304:primary_derivation",
          "conclusion_id": "DER-9304",
          "grouping_origin": "declared_derivation",
          "applicable_terms": [
            "S0_lean_core_host"
          ],
          "evidence_receipt": "dag/derivations/integration/h3_completion_2026-11-15/receipts/evidence/h3_discharge_second.json",
          "verification_type": "formally_checked",
          "conclusion_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
          "jointly_required_premises": [
            {
              "note": "Node DER-9304 requires the constructive host admitted by OWE-01.",
              "edge_kind": "supplies_terms",
              "premise_id": "OWE-01",
              "premise_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
              "is_jointly_required": true
            }
          ]
        }
      ],
      "motivation_links": [],
      "lean_module": "WitnessedDifference.H3DischargeSecond",
      "lean_file": "lean4/WitnessedDifference/H3DischargeSecond.lean",
      "lean_theorems": [
        "one_rename_does_not_return",
        "two_renames_return",
        "carrying_converse",
        "size_unchanged_under_swap",
        "step_image_is_swapped_step",
        "concrete_size_gap",
        "fewest_changes_on_step",
        "split_mono_on_step",
        "rename_keeps_formula"
      ],
      "lean_receipt": "dag/derivations/integration/h3_completion_2026-11-15/receipts/evidence/h3_discharge_second.json",
      "rust_checks": [
        "code/rust/checks/checks_g10/tests/h3_discharge_second.rs"
      ],
      "verification_mode": "NONE",
      "receipt_binding_scope": "CHECK_REGISTERED_NO_EXECUTION_RECEIPT",
      "evidence_state": {
        "lean_source_present": true,
        "lean_receipt_present": true,
        "lean_receipt_verified": true,
        "missing_registered_rust_paths": [],
        "gated_execution_summary": "NONE",
        "rust_current_receipt": false
      },
      "source_spans": [
        {
          "kind": "dag_statement",
          "line_span": [
            115209,
            115209
          ],
          "source_path": "dag/derivation_dag.json",
          "source_blob_sha256": "b6fec73c6511a4a13fb042c6617a9dfc1c6e1435aa87085636f74571a036774a"
        }
      ],
      "negative_witnesses": [],
      "counterexamples_and_excluded_scope": [],
      "subject_taxonomy": {
        "topic_review": "statement-reviewed",
        "claim_role": "verification",
        "descriptive_slug": "directed-edge-return-under-two-renames-and-one-step-size-check",
        "primary": "MSC2020 20: Group theory and generalizations (group-theory)",
        "secondary": [
          "MSC2020 68Q42: Grammars and rewriting systems (rewriting)"
        ],
        "rationale": "One swap changes the directed edge and two return it. On the concrete step size increases by one and the renamed comparison preserves the difference."
      }
    }
  ],
  "included_term_definitions": {
    "S0_lean_core_host": [
      {
        "title": "Constructive Type-Theoretic Host Substrate (S0)",
        "statement": "The dependent type theory of Lean 4.33.0 (types, functions, inductive types, equality, quotients, propext, and Quot.sound) is supplied by the formal host environment and is not derived from the initial mark '<>' or empty nothingness alone.",
        "supplier_id": "OWE-01",
        "status_detail": "SUPPLIED_HOST_TERMS"
      }
    ]
  },
  "included_dependencies": [
    {
      "from": "OWE-01",
      "to": "DER-9304",
      "kind": "supplies_terms",
      "note": "Node DER-9304 requires the constructive host admitted by OWE-01."
    }
  ],
  "included_passages": [],
  "missing_evidence_warnings": [
    "DER-9304 (H3-SECOND-CARRYING-CONVERSE): Lean 4 proof verified (WitnessedDifference.H3DischargeSecond); Rust check registered but lacks a current execution receipt."
  ],
  "omitted_count": 0,
  "omitted_by_budget": []
}

### Depth-two term cluster for DER-9304

{"root_result_id": "DER-9304", "snapshot_revision": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4", "shared_terms": ["S0_lean_core_host"], "nodes": [{"result_id": "DER-9304", "title": "Carrying converse and one rename on the second carrier", "bucket": "DERIVED", "status_detail": "LEAN4_AND_RUST_VERIFIED", "effective_status": "ESTABLISHED", "holds_on": ["S0_lean_core_host"], "discharged_by": [], "primary_subject_code": "20", "descriptive_slug": "directed-edge-return-under-two-renames-and-one-step-size-check"}, {"result_id": "OWE-01", "title": "Constructive Type-Theoretic Host Substrate (S0)", "bucket": "OWED", "status_detail": "SUPPLIED_HOST_TERMS", "effective_status": "SUPPLIED_TERMS", "holds_on": ["S0_lean_core_host"], "discharged_by": [], "primary_subject_code": "03B38", "descriptive_slug": "lean-foundation-host"}], "edges": [{"from": "OWE-01", "to": "DER-9304", "kind": "supplies_terms", "note": "Node DER-9304 requires the constructive host admitted by OWE-01."}]}

### dag/derivations/integration/h3_completion_2026-11-15/accounts/der_9304_second.md lines 1–85

# DER-9304

- id: DER-9304
- seed: second
- pin commit: github.com/dbccpage/H3V7N5QF e38945d146faaa2c60dcae96cb6b6c6c5123bf38

Gap text: "Only-if carrying map and split monotonicity. The converse, the pair search, Second/Cost.lean, and Second/Rename.lean have no live home."

## Gap clauses

### Only-if carrying map

The only-if direction is not a theorem of the registered module `WitnessedDifference.H3DischargeSecond`. `lean4/WitnessedDifference/H3SeedBaseSecond.lean` is not a DAG node and not a Lake root, so it is not a witness of this node.

- witness: none on the registered module
- status: still-open
- source paths: `lean4/Second/Carry.lean`

### Split monotonicity

Already live outside this discharge. Not restated here.

- witness: `WitnessedDifference.CarryingMapObstruction.split_mono`, `WitnessedDifference.CarryingMapObstruction.least_split_mono`
- status: witnessed
- source paths: `lean4/WitnessedDifference/CarryingMapObstruction.lean`, `lean4/Second/Step.lean`

### The converse

On the arb edge `(0, 1)`: one swap of 0 and 1 is not a return, and the same swap again returns the edge.

- witness: `WitnessedDifference.H3DischargeSecond.carrying_converse` (`one_rename_does_not_return`, `two_renames_return`)
- note: that witness is the arb edge. The general merge case is not a theorem of this module. `lean4/WitnessedDifference/H3AccountSecond.lean` and `lean4/WitnessedDifference/H3SeedBaseSecond.lean` are not DAG nodes and not Lake roots.
- status: witnessed for the arb edge `(0, 1)`
- source paths: `lean4/Second/Carry.lean`

### The pair search

The bound-3 carrying pair search is called, not re-coded. It is not a Lean theorem.

- witness: `checks_g10::h3_close_base_second::second_carrying_pair_search_matches_pin`, called by `checks_g10::h3_discharge_second::discharge_second`
- status: witnessed
- source paths: `code/second/reach.py`, `code/rust/checks/checks_g10/src/h3_close_base_second.rs`, `code/rust/checks/checks_g10/tests/h3_seed_base_second.rs`

### Second/Cost.lean

On one concrete state (terms 0 and 1, assertion `(0, 1)`), adding the reverse assertion raises the size by 1.

- witness: `WitnessedDifference.H3DischargeSecond.concrete_size_gap`
- status: witnessed for that one state
- source paths: `lean4/Second/Cost.lean`, `code/second/cost.py`

Helper lemmas of `lean4/Second/Cost.lean` are not each restated. Not restated here: `Step3.size_le`, `Reach3.size_le`, `fewest_changes3_lower_A`, `fewest_changes3_lower_B`, `reach3_by_additions`, `additions_count`, `fewest_changes3_A`, `fewest_changes3_B`, `oneTerm_unreachable_A`, `oneTerm_unreachable_B`, `lostA_eq_zero_of_reach3`, `costA_eq_size_of_reach3`. `lean4/WitnessedDifference/H3SeedBaseSecond.lean` is not a DAG node and not a Lake root. Those statements are not witnesses of this node.

- witness: none for a lemma-by-lemma restatement
- status: still-open
- source paths: `lean4/Second/Cost.lean`

### Second/Rename.lean

One concrete transposition, `swap01` on `{0, 1}`, on one concrete state. The size is unchanged, and the step image is the swapped step. No `Equiv.Perm`.

- witness: `WitnessedDifference.H3DischargeSecond.size_unchanged_under_swap`, `WitnessedDifference.H3DischargeSecond.step_image_is_swapped_step`; the same transposition is computed by `checks_g10::h3_discharge_second::swap_rename_preserves_one_edge`
- status: witnessed for that one state and that one step
- source paths: `lean4/Second/Rename.lean`, `code/second/reach.py`

Helper lemmas of `lean4/Second/Rename.lean` are not each restated. Not restated here: `Step3.rename`, `Reach3.rename`, `size_rename` for an arbitrary injective map, `rename_symm_apply`, `exists_perm_of_ne`, `result_iff_A`, `result_iff_B`, `fewest_changes3_every_writing_A`, `fewest_changes3_every_writing_B`.

- witness: none for a lemma-by-lemma restatement
- status: still-open
- source paths: `lean4/Second/Rename.lean`

## Theorem names

- `WitnessedDifference.H3DischargeSecond.one_rename_does_not_return`
- `WitnessedDifference.H3DischargeSecond.two_renames_return`
- `WitnessedDifference.H3DischargeSecond.carrying_converse`
- `WitnessedDifference.H3DischargeSecond.size_unchanged_under_swap`
- `WitnessedDifference.H3DischargeSecond.step_image_is_swapped_step`
- `WitnessedDifference.H3DischargeSecond.concrete_size_gap`

## Rust fns

- `checks_g10::h3_discharge_second::discharge_second`
- `checks_g10::h3_discharge_second::swap_rename_preserves_one_edge`
- called: `checks_g10::h3_close_base_second::second_carrying_pair_search_matches_pin`

### dag/derivations/integration/h3_completion_2026-11-15/ARCHIVE_GATE.md lines 1–41

# Archive gate for H3V7N5QF@e38945d

**Frozen on 16 November 2026.** H3V7N5QF stays frozen at the pin until Jeremy unfreezes it. See [FROZEN.md](FROZEN.md).

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`. Counts below were taken from a shallow clone of that commit, the historical archive at `atlas/archive/000_genesis/004_genesis_ongoing/`, the pin delta now under `pins/e38945d/`, and the ten inventories in `inventories/`. This file adds no theorem.

GitHub can be archived when both of these are true.

1. Every path in [pin_files.tsv](pin_files.tsv) has `byte_home` `archive-match` or `pin-delta`.
2. Every row in [derivations.tsv](derivations.tsv) with `blocks_archive=yes` has `recovery=full`.

## Files

[pin_files.tsv](pin_files.tsv) lists all 1902 files at the pin. Columns: `path`, `derivation`, `byte_home`, `lean_inventory_status`.

| byte_home | files |
|---|---:|
| archive-match | 1779 |
| pin-delta | 123 |
| missing | 0 |

`archive-match` means the historical archive has the same text after newline normalization. `pin-delta` means the pin bytes are the files under `atlas/archive/000_genesis/004_genesis_ongoing/pins/e38945d/`, named in that directory's `SHA256SUMS.txt`. The historical archive was not edited. Five archive paths are absent from the pin and are not part of this gate: `run_contract.md`, `tests/test_live_round_axiom_policy.py`, and three files under `meta/next_ten/02-relation-cross-guard/derivation/` (`cost.py`, `evidence/cost_checks.json`, `evidence/formal_status.json`).

Fifteen blocking seeds stay partial: base, second, third, fourth, fifth, sixth, seventh, eighth, ninth, tenth, sixteenth, twentysecond, twentythird, twentyfourth, and twentyfifth. Their pin paths are listed in [open_seed_files.tsv](open_seed_files.tsv). Every pin path also stays in [pin_files.tsv](pin_files.tsv).

## Seeds with blocks_archive=yes

A seed is `full` when an Omega derivation accounts for the pin derived claims and its computed checks, and names the source paths. A seed is not `full` while its account sets `full_recovery_honest: no`, or names a pin claim as open, not carried, or outside its carrier; `checks_g10` tests `h3_recovery_dispositions` enforce this. Seventeenth is full by the DER-503 refutation. Ten blocking rows are `recovery=full`. Fifteen stay `partial` because the named account still leaves a clause open. Condition 2 is not met. The source repository was not archived.

| derivation | files | recovery | omega nodes | what full recovery still requires |
|---|---:|---|---|---|
| base | 57 | partial | DER-87, OWE-5000, DER-9303 | Basic.lean and Cost.lean stay open on DER-9303. |
| second | 69 | partial | DER-147, OWE-5001, DER-9304 | The only-if direction of the carrying map is not a theorem of DER-9304. Second/Cost.lean and Second/Rename.lean stay open. |
| third | 67 | partial | DER-149, OWE-5002, DER-9305 | Answers, Contain, and Step stay open beyond the witnessed headlines. |
| fourth | 111 | partial | DER-149, OWE-5003, DER-9306 | D17, D18 on a general counted state, and the Answers, State, and Step declarations stay open. |
| fifth | 111 | partial | DER-9307, OWE-5004 | D3, D5, D6, D9, D10, and D14 stay open. Row D19 is not assigned to another seed. |
| sixth | 110 | partial | DER-9308, OWE-5005 | D2 through D7, D9, and D10 stay open. Row D19 is not assigned to another seed. |
| seventh | 59 | partial | DER-9309, OWE-5006 | The pin's Step7 also removes and identifies; DER-9309 covers walks that only add. The lower bound over the pin's class (fewest_changes7_lower, shortest_are_additions), the removal and identification steps, and renaming for every permutation stay open. |
| eighth | 110 | partial | DER-99, OWE-42, OWE-5007, DER-9310 | The named cost and reach stay open. The two-name statement for every well-formed state stays OWE-42. |
| ninth | 59 | partial | DER-99, OWE-5008, DER-9311 | Fewest changes for every well-formed state and every writing, commutation of a general renaming with each change, the eighth-reach lower bound of 2 from the eighth given, and orbit counts for more than two terms past total 6 stay open. The two-term count is not the twenty-fourth orbit count. |
| tenth | 47 | partial | DER-146, DER-172, OWE-5009, DER-9312 | The identification case of relation exchange in Tenth/Rename.lean, totality of the three-outcome classification as a function, the 2-term 4-round census, and the bare criterion for every state stay open. Reading C-L2 is stated on DER-9312. |

### atlas/archive/000_genesis/004_genesis_ongoing/pins/e38945d/PIN_DELTA.md lines 1–29

# H3V7N5QF at e38945d

The [historical Genesis archive](../../) holds 1,897 files. Its root toolchain is
Lean 4.35.0. This directory holds 123 files from the Lean 4.33.1 checkout at
`e38945d146faaa2c60dcae96cb6b6c6c5123bf38`. Its [README](README.md) belongs
to that checkout. [Upstream revision](https://github.com/dbccpage/H3V7N5QF/tree/e38945d146faaa2c60dcae96cb6b6c6c5123bf38)

To locate a file from the pin, look up its relative path in the
[pin inventory](../../../../../../dag/derivations/integration/h3_completion_2026-11-15/pin_files.tsv).

- For the 1,779 `archive-match` rows, read the path under the [archive root](../../).
- For the 123 `pin-delta` rows, read it here. At 113 of those paths, the historical
  archive holds a different text. The other 10 occur only in the pin.

[SHA256SUMS.txt](SHA256SUMS.txt) records the 123 archived checkout files. Run
`sha256sum -c SHA256SUMS.txt` in this directory to verify them. Comparing these
files with upstream Git blobs gives 26 byte-identical matches and 97 matches after
converting CRLF to LF. All 1,779 archive-match files match their upstream blobs byte for byte.

Five paths belong only to the historical snapshot. They are `run_contract.md`,
`tests/test_live_round_axiom_policy.py`, and three files under
`meta/next_ten/02-relation-cross-guard/derivation/` named `cost.py`,
`evidence/cost_checks.json`, and `evidence/formal_status.json`.

The upstream change from this pin through `5f17589` adds the freeze notice.
The recovery register records ten fully accounted seeds and fifteen partial seeds.
The `meta/` material and the Python files retain their historical evidence status.
[Freeze record](../../../../../../dag/derivations/integration/h3_completion_2026-11-15/FROZEN.md) ·
[Archive gate](../../../../../../dag/derivations/integration/h3_completion_2026-11-15/ARCHIVE_GATE.md)

### education/004_u1_genesis/foundations/genesis_ongoing.md lines 1–24

# Genesis-Ongoing inventory (dbccpage/H3V7N5QF)

Read-only clone: `C:\Users\a343o\AppData\Local\Temp\run_f-src\H3V7N5QF`, commit `9da20199101160aadf0aa3f66ec51e6652cdc008` (`Merge pull request #55 from dbccpage/add-apache-2-0-license`). Lean was not built. Axiom dependence is taken from the committed `evidence/**/lean_axioms.txt` reports. Comparison object language: `dbccpage/19L57G1` at `85a83ae7ce64dc2123ff218568a4ecd37e566d33` (`lean4/Derivation/Basic.lean`), not copied into this file's repository.

## Layout

The four directories named in the brief are present. Nothing named there is missing.

| Path | Role |
|---|---|
| `lean4/` | Lake package for the base seed `H3V7N5QF` and derivations Second through Twentyfirst. Toolchain file `lean4/lean-toolchain`. |
| `lean4_core/` | Separate Lake package for Twentysecond, Twentythird, Twentyfourth, Twentyfifth. No modules of those four sit under `lean4/`. |
| `evidence/` | One `summary.json` and one `lean_axioms.txt` for the base and for each numbered derivation, plus the base exploration tables. |
| `research/` | `notes.md`, `reading_the_seed.md`, `identification_only.py`, and per-derivation reading notes. `research/notes.md` says those notes are not cited as evidence. |

Also present, and not part of the four named directories: `code/`, `tests/`, `paper/`, `prompt/`, `ci/`, `meta/`, `.github/`, `.claude/`. There is no top-level `README.md`. `meta/README.md` fences `meta/` off the derivations: its Genesis vocabulary is not an input, and a claim there is not an inherited theorem.

## What is new relative to the 19L57G1 object language

`19L57G1`'s object language, in `lean4/Derivation/Basic.lean`, is a regime: counts of admitted data, form arities, instances `Inst`, all-tuples rules, and separation requirements. Admission events are `supply`, `admitDatum`, `admitForm`, `admitInst`, `admitRuleAll`, and `impose`. Observation is a context with holes (`Ctx`), plugged uniformly, with `derivable`, `collapsed`, and `separable`. The two Challenge-3 regimes are `R2L` and `R2F`. Later modules in that repository add, still inside that language, a transition codebook, primitive candidates, refusal frontiers, and a higher-cell boundary rule. This continuation does not import those modules and does not declare `Regime`, `Event`, `Inst`, or `Ctx`.

`H3V7N5QF` adds a different sealed language, starting from `prompt/seed_prompt.md`: terms, an assertion written `xry`, the given `arb`, a ban on `xrx`, and exactly four changes (identify two terms, remove an assertion, add a term, add an assertion). Obstruction, refusal, and "build structure" are a protocol around those four changes. Later seeds change that language. They do not add the regime events above. `meta/immune_system/genesis_correspondence.md`, which is outside the seal and pinned to `19L57G1` at `89fc568a61eb22100edf4070d40eb1449c350ed4`, records the 4 local change kinds and the 13 presentation classes as different, and records an isomorphism of the declared alphabets as refuted.

Pre-Genesis, S(n), and MSS-N do not occur as declarations, seeds, or ledger claims in this clone. A search of `*.lean`, `*.md`, `*.py`, `*.json`, and `*.txt` found no `Pre-Genesis`, `pregenesis`, `MSS-N`, `MSSN`, or `S(n)`.

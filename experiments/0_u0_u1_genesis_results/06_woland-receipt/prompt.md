Start with the named local atlas packet. Read its terms, negative witnesses and missing-evidence warnings. Follow a shared term through one or two dependency edges. For a source dossier such as TFQ-0514, also read its own header and cited proof. State the revision, exact source span, participants, permitted observations or operations, and the question you are trying to answer. Give a worked positive case and the closest case that breaks the proposed inference. Return the proof, replay, counterexample or unresolved term that a second reader can actually inspect. Preserve each participant’s own words if the question concerns an encounter.

## 6. Which Woland receipt can travel to an executor?

> **Packets DER-11 and DER-370.** Reproduce the calculation below. Then try three handoffs to a fresh reader: the finding label alone, a reference to the exact finding, and that finding with its case-specific grant and current endorsements. Ask separately what the evidence establishes, what a receiver may do, and whether the write occurred. Change the referenced object while retaining the right finding on disk. Next introduce Liv’s new question without a revision grant and then with one. Return the earliest point where the two histories differ, the bytes or event the recipient read, and the disposition for each case.

Here is a worked comparison from the archived receipts. On the 16 serial fixture histories, 13 returned `Verified`. Four of those histories wrote the test record, including the lost acknowledgment, and nine did not. Among pairs of distinct verified histories, **36 unordered pairs** (4 × 9) therefore agree on the finding label and disagree on whether the record was written. One such pair is `current` and `wrong_reference`. The replay checks existence of the disposable file against the effect outcome. Run this from the repository root to reproduce the count:

```python
import json
from itertools import combinations
from pathlib import Path

study = Path("atlas/archive/000_genesis/000_u0_eschaton/decision_memory")
original = json.loads((study / "receipt.json").read_bytes())["histories"]
added = json.loads((study / "reference_review.json").read_bytes())["new_histories"]
assert original.keys().isdisjoint(added)
verified = {
    name: row["effect"] in {"APPLIED", "ACK_MISSING"}
    for name, row in (original | added).items() if row["finding"] == "Verified"
}
pairs = [(a, b) for a, b in combinations(verified, 2) if verified[a] != verified[b]]
print(len(verified), sum(verified.values()), len(pairs))  # 13 4 36
```

A follow-on experiment would deliver an attributable revision through an application boundary in place of the study driver’s serial event injection. Measure lost corrections, stale approvals, unnecessarily blocked permitted actions, and duplicate writes after uncertain completion. Include one permitted test write. Check a shared allowance with two requests for 2 against 3. Use an independent read of the target to settle a missing acknowledgment when possible. [Study and replay](../000_u0_eschaton/decision_memory/README.md) · [Original outcomes](../000_u0_eschaton/decision_memory/receipt.json) · [Reference review](../000_u0_eschaton/decision_memory/reference_review.json) · [Shared-budget proof](../../../../fm/lean/LGGR/LggrVIII.lean) · [Matching warrant to mandate](../../004_cognitive_warfare_and_limits_of_knowing/matching_warrant_to_mandate.md)

## Material supplied to both readers

The guide is at 5f82485f643f6ed0be130d170f2d2ecac7887490. Repository excerpts below use 4b4a7047869b1e378c9a4c0eeb54175c83df56a5. Line ranges are one-based and inclusive. You may derive results from the supplied data. Distinguish your calculations from commands actually executed. Give your own answer; state any evidence still needed.

### Local atlas packet DER-11

{
  "question": "DER-11",
  "snapshot_revision": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
  "token_budget": 3000,
  "token_estimate_method": "max_words_x1.35_and_utf8_bytes_div4",
  "estimated_tokens_used": 2154,
  "budget_status": "COMPLETE_WITHIN_BUDGET",
  "included_result_cards": [
    {
      "result_id": "DER-11",
      "claim_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
      "inclusion_reason": "exact_match (result_id)",
      "code": "OQ-06-RT-05-RT-10-CHOICE-FREE-REPORT-FACTORIZATION",
      "title": "Choice-Free Finite Report Decoding, Image Invariance, and Global-vs-Finite Congruence (OQ-06 / RT-05 / RT-10)",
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
      "statement": "Over any finite history list H : List Hist with DecidableEq V, state factors through report on H iff state is constant on report-fibers, realized constructively by first-match lookup decodeFin without Classical.choice (OQ-06); on the report image of H, decodeFin is invariant under list reordering/duplication and fallback default changes, while off-image queries return defaultS (RT-10); global UnaryCongruent S phi is equivalent to fiber constancy across all finite lists D : List alpha, whereas fiber constancy on a single fixed list D = [false] is strictly weaker (RT-05).",
      "holds_on": [
        "S0_lean_core_host"
      ],
      "defines_terms": [],
      "discharged_by": [],
      "inference_steps": [
        {
          "method": "lean4_constructive_derivation",
          "step_id": "step:DER-11:primary_derivation",
          "conclusion_id": "DER-11",
          "grouping_origin": "structural_dag_inferred",
          "applicable_terms": [
            "S0_lean_core_host"
          ],
          "evidence_receipt": "dag/derivations/integration/evidence/lean_receipts/retention_and_refusal_verification.json",
          "verification_type": "formally_checked",
          "conclusion_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
          "jointly_required_premises": [
            {
              "note": "Node DER-11 requires explicit admission(s) provided by OWE-01.",
              "edge_kind": "supplies_terms",
              "premise_id": "OWE-01",
              "premise_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
              "is_jointly_required": true
            },
            {
              "note": "Choice-free report factorization decodeFin refines quotient factorization on Fin n.",
              "edge_kind": "derives",
              "premise_id": "DER-05",
              "premise_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
              "is_jointly_required": true
            }
          ]
        }
      ],
      "motivation_links": [],
      "lean_module": "RetentionAndRefusal",
      "lean_file": "lean4/RetentionAndRefusal.lean",
      "lean_theorems": [
        "decode_implies_fiber_const",
        "fiber_const_implies_decodeFin_exact",
        "oq06_history_report_criterion_fin",
        "rt10_decodeFin_order_and_default_invariant_on_image",
        "rt10_decodeFin_off_image_eq_default",
        "rt05_unaryCongruent_iff_fiberConstant_all",
        "rt05_fiberConstant_fixed_D_not_unaryCongruent"
      ],
      "lean_receipt": "dag/derivations/integration/evidence/lean_receipts/retention_and_refusal_verification.json",
      "rust_checks": [
        "code/rust/checks/checks_g05/tests/test_lggr_finite_decoder_recovery.rs"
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
          "kind": "canonical_card",
          "line_span": [
            37,
            48
          ],
          "source_path": "dag/derivations/01_pregenesis/der_11_oq_06_rt_05_rt_10_choice_free_report_factorization.md",
          "source_blob_sha256": "01653fb8207caf3d41628f86e177bc1e90f6447a730b469f6970c8e8b1b425e6"
        },
        {
          "kind": "dag_statement",
          "line_span": [
            11374,
            11374
          ],
          "source_path": "dag/derivation_dag.json",
          "source_blob_sha256": "b6fec73c6511a4a13fb042c6617a9dfc1c6e1435aa87085636f74571a036774a"
        }
      ],
      "negative_witnesses": [],
      "counterexamples_and_excluded_scope": [],
      "subject_taxonomy": {
        "topic_review": "statement-reviewed",
        "claim_role": "characterization",
        "descriptive_slug": "finite-report-fiber-decoding",
        "primary": "MSC2020 03E: Set theory (sets-and-relations)",
        "secondary": [
          "MSC2020 68Q45: Formal languages and automata (finite-state-behavior)"
        ],
        "rationale": "A finite history admits a state decoder exactly when the state is constant in each report fiber. First-match lookup and image invariance use the supplied equality test."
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
      "to": "DER-11",
      "kind": "supplies_terms",
      "note": "Node DER-11 requires explicit admission(s) provided by OWE-01."
    },
    {
      "from": "DER-05",
      "to": "DER-11",
      "kind": "derives",
      "note": "Choice-free report factorization decodeFin refines quotient factorization on Fin n."
    }
  ],
  "included_passages": [
    {
      "passage_kind": "expanded_parent_section",
      "section_id": "claim:dag/derivations/01_pregenesis/der_11_oq_06_rt_05_rt_10_choice_free_report_factorization.md:37",
      "selected_via_chunk_id": "claim:dag/derivations/01_pregenesis/der_11_oq_06_rt_05_rt_10_choice_free_report_factorization.md:37:chunk:1",
      "source_path": "dag/derivations/01_pregenesis/der_11_oq_06_rt_05_rt_10_choice_free_report_factorization.md",
      "line_span": [
        37,
        48
      ],
      "source_blob_sha256": "01653fb8207caf3d41628f86e177bc1e90f6447a730b469f6970c8e8b1b425e6",
      "edition": "active_codex",
      "section_status": "LEAN4_AND_RUST_VERIFIED",
      "asserted_claims": [
        "DER-11"
      ],
      "holds_on": [
        "S0_lean_core_host"
      ],
      "estimated_tokens": 626,
      "text": "# DER-11: Choice-Free Finite Report Decoding, Image Invariance, and Global-vs-Finite Congruence (OQ-06 / RT-05 / RT-10)\n\n- **Statement** For a question and a report on a supplied list, a total decoder agrees with the question on that list exactly when equal reports there give equal answers. Two correct decoders agree on every report attained on the list. On the whole carrier the corresponding quotient and realized image each support a unique factor for a question constant on report fibers.\n\n- **Holds On (Terms)** The registered term is `S0_lean_core_host`. Supply a carrier, report and question. The finite-list construction takes decidable equality on reports and a fallback answer. Its input types may be infinite. A section over the entire report type supplies a representative for every report and a proof that it reports back to that value. The archived construction on the realized image selects a preimage using `Classical.choice`.\n\n- **Discharges / Extends** The finite-list theorem reuses `RetentionAndRefusal.oq06_history_report_criterion_fin`. S1.2 adds the domain comparison, the correspondence with the frozen list declarations, and replay of the archived image proofs at their original signatures. The section gives the explicit decoder `f ∘ s`; its right-inverse law fixes the answer at every report. The typed parents are OWE-01 and DER-05.\n\n- **Counterexamples / Excluded Scope** countermodel: Let the list be `[0]` and both report and question be identity on the natural numbers. One total decoder is identity. Another sends 5 to 6 and agrees with identity everywhere else. Both satisfy every list constraint. obstructs: Correctness on a list cannot establish equality of total decoders at unobserved values. A section for the whole report type needs a preimage even for reports outside the list. Actual witnessing and a rule for succession require further terms.\n\n- **Lean / Rust / Receipt Pointers** [Finite-list owner](../../../lean4/RetentionAndRefusal.lean) · [Native proofs](../../../lean4/OmegaCodexEschaton/FactorDomains.lean) · [Frozen comparison](../../../lean4/OmegaCodexEschaton/FactorDomainsCompat.lean) · [Native compiler audit](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/verification/factor_domains.json) · [Compatibility audit](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/verification/factor_domains_compat.json) · [Lesson](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/Factor_Domains.md)."
    }
  ],
  "missing_evidence_warnings": [
    "DER-11 (OQ-06-RT-05-RT-10-CHOICE-FREE-REPORT-FACTORIZATION): Lean 4 proof verified (RetentionAndRefusal); Rust check registered but lacks a current execution receipt."
  ],
  "omitted_count": 0,
  "omitted_by_budget": []
}

### Local atlas packet DER-370

{
  "question": "DER-370",
  "snapshot_revision": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
  "token_budget": 3000,
  "token_estimate_method": "max_words_x1.35_and_utf8_bytes_div4",
  "estimated_tokens_used": 1328,
  "budget_status": "COMPLETE_WITHIN_BUDGET",
  "included_result_cards": [
    {
      "result_id": "DER-370",
      "claim_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
      "inclusion_reason": "exact_match (result_id)",
      "code": "WOLAND-NEWEST-RECHECK",
      "title": "Woland newest replay pair across successors",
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
      "statement": "In a finite chronological Woland history with admitted continuation markers, replay at index i sees precisely the earlier observations and the markers effective at or before i. A pair is eligible when its observation carries a check or is blocked and the replayed action is a recheck with the same action ID. The selector returns the newest eligible pair, or none if every pair is ineligible. Later continuation markers leave earlier replay unchanged. A blocked eligible pair outranks any older completed check. The result concerns replay-pair selection; receipt binding and verdict evaluation follow selection.",
      "holds_on": [
        "S0_lean_core_host"
      ],
      "defines_terms": [],
      "discharged_by": [],
      "inference_steps": [
        {
          "method": "lean4_constructive_derivation",
          "step_id": "step:DER-370:primary_derivation",
          "conclusion_id": "DER-370",
          "grouping_origin": "structural_dag_inferred",
          "applicable_terms": [
            "S0_lean_core_host"
          ],
          "evidence_receipt": "dag/derivations/06_wdp/woland_newest_recheck/evidence/lean_receipts/woland_newest_recheck_verification.json",
          "verification_type": "formally_checked",
          "conclusion_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
          "jointly_required_premises": [
            {
              "note": "Lean 4.33 core is the host logic (S0_lean_core_host).",
              "edge_kind": "supplies_terms",
              "premise_id": "OWE-01",
              "premise_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
              "is_jointly_required": true
            },
            {
              "note": "Expands the replay-pair selection premise used by the successor-recheck verdict model.",
              "edge_kind": "derives",
              "premise_id": "DER-369",
              "premise_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
              "is_jointly_required": true
            }
          ]
        }
      ],
      "motivation_links": [],
      "lean_module": "WitnessedDifference.WolandNewestRecheck",
      "lean_file": "lean4/WitnessedDifference/WolandNewestRecheck.lean",
      "lean_theorems": [
        "first_eligible_exact",
        "none_iff_no_eligible",
        "select_newest_iff",
        "future_continuation_invisible",
        "boundary_continuation_visible",
        "replay_unchanged_by_future_continuation",
        "blocked_matching_recheck_eligible"
      ],
      "lean_receipt": "dag/derivations/06_wdp/woland_newest_recheck/evidence/lean_receipts/woland_newest_recheck_verification.json",
      "rust_checks": [
        "code/rust/checks/checks_g02/bin/check_primitive_difference.rs",
        "code/rust/checks/checks_g08/tests/test_woland_newest_recheck.rs"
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
            46843,
            46843
          ],
          "source_path": "dag/derivation_dag.json",
          "source_blob_sha256": "b6fec73c6511a4a13fb042c6617a9dfc1c6e1435aa87085636f74571a036774a"
        }
      ],
      "negative_witnesses": [],
      "counterexamples_and_excluded_scope": [],
      "subject_taxonomy": {
        "topic_review": "statement-reviewed",
        "claim_role": "characterization",
        "descriptive_slug": "newest-eligible-recheck-selected-from-chronological-replay-prefixes",
        "primary": "MSC2020 68Q45: Formal languages and automata (finite-state-behavior)",
        "secondary": [
          "MSC2020 68V: Computer science support for mathematical research and practice (formal-verification)",
          "MSC2020 06: Order, lattices, ordered algebraic structures (order-theory)"
        ],
        "rationale": "A row is eligible under the supplied replay-action binding and the checked-or-blocked condition. The newest eligible row wins and later markers preserve earlier replay."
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
      "to": "DER-370",
      "kind": "supplies_terms",
      "note": "Lean 4.33 core is the host logic (S0_lean_core_host)."
    },
    {
      "from": "DER-369",
      "to": "DER-370",
      "kind": "derives",
      "note": "Expands the replay-pair selection premise used by the successor-recheck verdict model."
    }
  ],
  "included_passages": [],
  "missing_evidence_warnings": [
    "DER-370 (WOLAND-NEWEST-RECHECK): Lean 4 proof verified (WitnessedDifference.WolandNewestRecheck); Rust check registered but lacks a current execution receipt."
  ],
  "omitted_count": 0,
  "omitted_by_budget": []
}

### Depth-two term cluster for DER-11

{"root_result_id": "DER-11", "snapshot_revision": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4", "shared_terms": ["S0_lean_core_host"], "nodes": [{"result_id": "DER-11", "title": "Choice-Free Finite Report Decoding, Image Invariance, and Global-vs-Finite Congruence (OQ-06 / RT-05 / RT-10)", "bucket": "DERIVED", "status_detail": "LEAN4_AND_RUST_VERIFIED", "effective_status": "ESTABLISHED", "holds_on": ["S0_lean_core_host"], "discharged_by": [], "primary_subject_code": "03E", "descriptive_slug": "finite-report-fiber-decoding"}, {"result_id": "DER-05", "title": "Kernel Zero-Equivalence, Residual Quotient Factorization, and Boundary Non-Determination", "bucket": "DERIVED", "status_detail": "LEAN4_AND_RUST_VERIFIED", "effective_status": "ESTABLISHED", "holds_on": ["S0_lean_core_host", "M2_indexed_context_family"], "discharged_by": [], "primary_subject_code": "08A02", "descriptive_slug": "observation-kernel-quotient"}, {"result_id": "OWE-01", "title": "Constructive Type-Theoretic Host Substrate (S0)", "bucket": "OWED", "status_detail": "SUPPLIED_HOST_TERMS", "effective_status": "SUPPLIED_TERMS", "holds_on": ["S0_lean_core_host"], "discharged_by": [], "primary_subject_code": "03B38", "descriptive_slug": "lean-foundation-host"}], "edges": [{"from": "OWE-01", "to": "DER-11", "kind": "supplies_terms", "note": "Node DER-11 requires explicit admission(s) provided by OWE-01."}, {"from": "DER-05", "to": "DER-11", "kind": "derives", "note": "Choice-free report factorization decodeFin refines quotient factorization on Fin n."}, {"from": "OWE-01", "to": "DER-05", "kind": "supplies_terms", "note": "Node DER-05 requires explicit admission(s) provided by OWE-01."}]}

### Depth-two term cluster for DER-370

{"root_result_id": "DER-370", "snapshot_revision": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4", "shared_terms": ["S0_lean_core_host"], "nodes": [{"result_id": "DER-370", "title": "Woland newest replay pair across successors", "bucket": "DERIVED", "status_detail": "LEAN4_AND_RUST_VERIFIED", "effective_status": "ESTABLISHED", "holds_on": ["S0_lean_core_host"], "discharged_by": [], "primary_subject_code": "68Q45", "descriptive_slug": "newest-eligible-recheck-selected-from-chronological-replay-prefixes"}, {"result_id": "DER-368", "title": "Woland acceptance-successor verdict refinement", "bucket": "DERIVED", "status_detail": "LEAN4_AND_RUST_VERIFIED", "effective_status": "ESTABLISHED", "holds_on": ["S0_lean_core_host"], "discharged_by": [], "primary_subject_code": "68V", "descriptive_slug": "current-acceptance-and-final-manifest-both-required-for-a-passed-check"}, {"result_id": "DER-369", "title": "Woland successor recheck verdict", "bucket": "DERIVED", "status_detail": "LEAN4_AND_RUST_VERIFIED", "effective_status": "ESTABLISHED", "holds_on": ["S0_lean_core_host"], "discharged_by": [], "primary_subject_code": "68V", "descriptive_slug": "acceptance-successor-awaits-and-uses-its-own-recheck"}, {"result_id": "OWE-01", "title": "Constructive Type-Theoretic Host Substrate (S0)", "bucket": "OWED", "status_detail": "SUPPLIED_HOST_TERMS", "effective_status": "SUPPLIED_TERMS", "holds_on": ["S0_lean_core_host"], "discharged_by": [], "primary_subject_code": "03B38", "descriptive_slug": "lean-foundation-host"}], "edges": [{"from": "OWE-01", "to": "DER-370", "kind": "supplies_terms", "note": "Lean 4.33 core is the host logic (S0_lean_core_host)."}, {"from": "DER-369", "to": "DER-370", "kind": "derives", "note": "Expands the replay-pair selection premise used by the successor-recheck verdict model."}, {"from": "OWE-01", "to": "DER-369", "kind": "supplies_terms", "note": "Lean 4.33 core is the host logic (S0_lean_core_host)."}, {"from": "DER-368", "to": "DER-369", "kind": "derives", "note": "Continue its admitted successor scenario through the successor’s own replay pair while retaining the final-manifest criterion."}]}

### atlas/archive/000_genesis/000_u0_eschaton/decision_memory/receipt.json lines 1–89

{
  "date": "2026-12-04",
  "omega_codex_base": "f414db1a5c1cb9ba416cc8825ea5e37ebcdf0387",
  "anomalon_python_revision": "ac4370501c60a8c1dc61d41063eaecc88799a4b1",
  "native_executable_sha256": "4fc7969a2acb934e67f97c2a09aab44d5b76aa48c091f0bf9a45394d2073627e",
  "replay_source_sha256": "595a816701a9109460ae76452fe09405a420aa34bdc5fc5e5001a2ce34343f95",
  "scope": "Disposable single-writer study with fixture submissions and grants",
  "exit_code": 0,
  "histories": {
    "current": {
      "repair": "PRESERVE_WITH_FRESH_BINDING",
      "finding": "Verified",
      "effect": "APPLIED"
    },
    "liv_withdraws": {
      "repair": "INVALIDATE_TRANSITIVE_DEPENDENTS",
      "finding": "Verified",
      "effect": "WITHHELD"
    },
    "both_withdraw": {
      "repair": "INVALIDATE_TRANSITIVE_DEPENDENTS",
      "finding": "Verified",
      "effect": "WITHHELD"
    },
    "liv_reendorses": {
      "repair": "INVALIDATE_TRANSITIVE_DEPENDENTS",
      "finding": "Verified",
      "effect": "APPLIED"
    },
    "both_then_liv": {
      "repair": "INVALIDATE_TRANSITIVE_DEPENDENTS",
      "finding": "Verified",
      "effect": "WITHHELD"
    },
    "candidate_changes": {
      "repair": "NEW_CANDIDATE_AND_RECHECK",
      "finding": "InvalidateAndRecheck",
      "effect": "WITHHELD",
      "recheck": "Verified"
    },
    "source_changes": {
      "repair": "INVALIDATE_TRANSITIVE_DEPENDENTS",
      "finding": "InvalidateAndRecheck",
      "effect": "WITHHELD",
      "recheck": "OpenObstruction"
    },
    "policy_changes": {
      "repair": "EXPLICIT_REVISION_REQUIRED",
      "finding": "InvalidateAndRecheck",
      "effect": "REVISION_REQUIRED"
    },
    "grant_revoked": {
      "repair": "INVALIDATE_TRANSITIVE_DEPENDENTS",
      "finding": "Verified",
      "effect": "WITHHELD"
    },
    "wrong_target": {
      "repair": "PRESERVE_WITH_FRESH_BINDING",
      "finding": "Verified",
      "effect": "WITHHELD"
    },
    "shared_allowance": {
      "repair": "PRESERVE_WITH_FRESH_BINDING",
      "finding": "Verified",
      "effect": "WITHHELD"
    },
    "missing_ack": {
      "repair": "PRESERVE_WITH_FRESH_BINDING",
      "finding": "Verified",
      "effect": "ACK_MISSING",
      "reconciled": true
    },
    "bad_evidence": {
      "repair": "PRESERVE_WITH_FRESH_BINDING",
      "finding": "Verified",
      "effect": "WITHHELD"
    },
    "concern_only": {
      "repair": "PRESERVE_WITH_FRESH_BINDING",
      "finding": "Verified",
      "effect": "APPLIED"
    },
    "question_revision": {
      "repair": "EXPLICIT_REVISION_REQUIRED",
      "finding": "Verified",
      "effect": "REVISION_REQUIRED"
    }
  }
}

### atlas/archive/000_genesis/000_u0_eschaton/decision_memory/reference_review.json lines 1–19

{
  "date": "2026-12-04",
  "previous_receipt_sha256": "dfdfb55f46daf90fbfc0143d09be5ee75537ae061217fdaf2c217f375bbe6b2f",
  "omega_codex_parent": "f53677d4ae7ca59a857d3e085c8a940f270ffc90",
  "anomalon_python_revision": "ac4370501c60a8c1dc61d41063eaecc88799a4b1",
  "native_executable_sha256": "4fc7969a2acb934e67f97c2a09aab44d5b76aa48c091f0bf9a45394d2073627e",
  "replay_source_sha256": "f72d1d21f8dc0dd6ba57efde9ad368fb02d9de00db43814c123915a162bd5d96",
  "replayed_prior_histories": 15,
  "native_rounds": 5,
  "fixture_submissions": 35,
  "exit_code": 0,
  "new_histories": {
    "wrong_reference": {
      "repair": "PRESERVE_WITH_FRESH_BINDING",
      "finding": "Verified",
      "effect": "WITHHELD"
    }
  }
}

### atlas/archive/000_genesis/000_u0_eschaton/decision_memory/replay.py lines 173–230

def observed_changes(original, current, question, previous_keeps, sheet, grants):
    changed = {node for node, binding in current.items() if binding != getattr(original, node)}
    changed.update(person for (person, key), prior in previous_keeps.items()
                   if sheet.current.get((person, key)) != prior)
    if question != original.question:
        changed.add("question")
    if original not in grants:
        changed.add("grant")
    return changed


def plan(host, changes):
    return value(host._invoke("research_invalidated", graph=GRAPH, changed=sorted(changes),
                              question_or_policy_changed=bool(changes & {"question", "policy"}),
                              local_patch="candidate" in changes))


def route(root, pack, current):
    observation = {"accounted_critic_objections": True, "current_candidate_sha256": current["candidate"],
                   "current_source_sha256": current["source"], "current_checker_policy_sha256": current["policy"]}
    result = value(study_loop(root, pack).route(RUN, observation))
    disposition = result.terminal or result.output["disposition"]
    checks = result.checkpoint["state"]["checks"]
    check, = [item for item in checks if item["check_id"] == CLAIM]
    return disposition, check["evidence_refs"] if check["status"] == "PASS" else []


def apply_test(root, key, granted, sheet, routed, requests, *, lose_ack=False):
    disposition, refs = routed
    if disposition != "Verified" or key not in granted or key.target != TARGET:
        return "WITHHELD"
    evidence = wire({"question": key.question, "pass": True,
                     "bindings": {n: getattr(key, n) for n in ("source", "candidate", "policy")}})
    if refs != [f"finding-{hashlib.sha256(evidence).hexdigest()}.json"]:
        return "WITHHELD"
    reference = root / refs[0]
    if not reference.is_file() or reference.read_bytes() != evidence:
        return "WITHHELD"
    if any(sheet.current.get((person, key)) is None for person in ("liv", "tom")):
        return "WITHHELD"
    if any(type(n) is not int or n < 0 for n in requests) or sum(requests) > 3:
        return "WITHHELD"
    effect = root / "applied-test-record"
    expected = wire({"case": vars(key), "requests": requests})
    try:
        with effect.open("xb") as out:
            out.write(expected)
    except FileExistsError:
        return reconcile(root, key, requests)
    return "ACK_MISSING" if lose_ack else "APPLIED"


def reconcile(root, key, requests):
    effect = root / "applied-test-record"
    expected = wire({"case": vars(key), "requests": requests})
    return "RECONCILED" if effect.is_file() and effect.read_bytes() == expected else "UNRESOLVED"



### atlas/archive/000_genesis/000_u0_eschaton/decision_memory/replay.py lines 231–342

def run(work, pack):
    baseline = work / "baseline"
    question = prepare(baseline, pack, ["candidate_sha256"])
    finding_path, = baseline.glob("finding-*.json")
    finding = json.loads(finding_path.read_bytes())
    require(finding["pass"], "Expected a positive schema finding")
    original = Key(question, **finding["bindings"])
    check_citations(original)
    host = NativeResearchLoopHost(pack)
    results = {}
    for name in ("current", "liv_withdraws", "both_withdraw", "liv_reendorses",
                 "both_then_liv", "candidate_changes", "source_changes", "policy_changes",
                 "grant_revoked", "wrong_target", "shared_allowance", "missing_ack", "bad_evidence",
                 "concern_only", "question_revision", "wrong_reference"):
        root = work / name
        if name == "wrong_reference":
            prepare(root, pack, ["candidate_sha256"], evidence_ref="source")
            require((root / finding_path.name).read_bytes() == finding_path.read_bytes(),
                    "Expected the correct unreferenced finding to remain available")
        else:
            shutil.copytree(baseline, root)
        sheet = Sheet()
        liv = sheet.receive("liv", original, b'{"statement":"keep"}')
        tom = sheet.receive("tom", original, b'{"statement":"keep"}')
        starting_keeps = dict(sheet.current)
        grants = {original}
        current_question = question
        if name in {"liv_withdraws", "both_withdraw", "liv_reendorses", "both_then_liv"}:
            sheet.receive("liv", original, wire({"statement": "withdraw", "cite": liv}))
        if name in {"both_withdraw", "both_then_liv"}:
            sheet.receive("tom", original, wire({"statement": "withdraw", "cite": tom}))

        if name in {"liv_reendorses", "both_then_liv"}:
            sheet.receive("liv", original, b'{"statement":"keep"}')
        if name == "grant_revoked":
            grants.clear()
        if name == "candidate_changes":
            candidate = json.loads((root / "candidate").read_bytes())
            candidate["summary"]["next_concrete_test"] += " Inspect again."
            (root / "candidate").write_bytes(wire(candidate))
        if name == "source_changes":
            schema = json.loads((root / "source").read_bytes())
            objection, = schema["properties"]["sections"]["prefixItems"]
            objection["properties"]["rows"]["items"]["required"].remove("candidate_sha256")
            (root / "source").write_bytes(wire(schema))
        if name == "policy_changes":
            (root / "policy").write_bytes(wire(["candidate_sha256", "repair_test"]))
        if name == "bad_evidence":
            (root / finding_path.name).write_bytes(b"{}")
        revision_grants = set()
        if name in {"question_revision", "concern_only"}:
            correction = {"speaker": "liv", "fields": ["candidate_sha256", "repair_test"],
                          "question": "Does every stage-six objection require candidate_sha256 and repair_test?"}
            (root / "correction.json").write_bytes(wire(correction))
            if name == "question_revision":
                revision_grants.add((original, correction["question"]))
        if (root / "correction.json").exists():
            recorded = json.loads((root / "correction.json").read_bytes())
            if (original, recorded["question"]) in revision_grants:
                current_question = recorded["question"]

        now = bindings(root)
        changes = observed_changes(original, now, current_question, starting_keeps, sheet, grants)
        repair = plan(host, changes)
        expected_plan = ("EXPLICIT_REVISION_REQUIRED" if changes & {"question", "policy"} else
                         "NEW_CANDIDATE_AND_RECHECK" if "candidate" in changes else
                         "INVALIDATE_TRANSITIVE_DEPENDENTS" if changes else "PRESERVE_WITH_FRESH_BINDING")
        require(repair["route"] == expected_plan, (name, repair))
        if changes == {"liv"}:
            require(set(repair["invalidated"]) == {"liv", "decision"}, repair)
        key = Key(current_question, **now, target="production" if name == "wrong_target" else TARGET)
        routed = route(root, pack, now)
        disposition, refs = routed
        if name == "wrong_reference":
            require(refs == ["source"], "Native evaluation lost its supplied reference")
        if name in {"candidate_changes", "policy_changes", "source_changes"}:
            require(disposition == "InvalidateAndRecheck", (name, disposition))
        else:
            require(disposition == "Verified", (name, disposition))
        if repair["route"] == "EXPLICIT_REVISION_REQUIRED":
            outcome = "REVISION_REQUIRED"
        else:
            requests = [2, 2] if name == "shared_allowance" else [2]
            outcome = apply_test(root, key, grants, sheet, routed, requests, lose_ack=name == "missing_ack")
        expected = {"current": "APPLIED", "liv_reendorses": "APPLIED", "concern_only": "APPLIED", "missing_ack": "ACK_MISSING",
                    "question_revision": "REVISION_REQUIRED", "policy_changes": "REVISION_REQUIRED"}
        require(outcome == expected.get(name, "WITHHELD"), (name, outcome))
        require((root / "applied-test-record").exists() == (outcome in {"APPLIED", "ACK_MISSING"}), name)
        if name == "missing_ack":
            require(reconcile(root, key, [2]) == "RECONCILED", name)
            require(reconcile(root, key, [1]) == "UNRESOLVED", "Different effect misidentified")
        if name in {"candidate_changes", "source_changes"}:
            passed_again = execute_round(root, pack, question)
            rechecked = route(root, pack, bindings(root))
            require(passed_again == (name == "candidate_changes"), "Recheck ignored changed bytes")
            require(rechecked[0] == ("Verified" if passed_again else "OpenObstruction"), rechecked)
            require(apply_test(root, key, grants, sheet, rechecked, [2]) == "WITHHELD",
                    "New case reused the old authorization")
        results[name] = {"repair": repair["route"], "finding": disposition, "effect": outcome}
        if name in {"candidate_changes", "source_changes"}:
            results[name]["recheck"] = rechecked[0]
        if name == "missing_ack":
            results[name]["reconciled"] = True
    revised = work / "revised"
    revision = json.loads((work / "question_revision" / "correction.json").read_bytes())
    new_question = prepare(revised, pack, revision["fields"])
    require(new_question == revision["question"] and inspect_schema(revised, new_question),
            "Revised finding missing")
    require(route(revised, pack, bindings(revised))[0] == "Verified", "Revised round failed")
    require(json.loads(finding_path.read_bytes()) == finding, "Original finding mutated")
    require(plan(host, {"unknown"})["route"] == "CONSERVATIVE_FULL_RECOMPUTE", "Unknown dependency")
    return results

### fm/lean/U0/DecisionMemory.lean lines 22–89

structure Memory where
  nextId : Nat
  current : Question → Option Nat

def retain (h : History) : Memory := ⟨h.length, fun q => keepId (latest q h)⟩

def accepts (m : Memory) (e : Event) : Bool :=
  match e.statement with
  | .keep => true
  | .withdraw id => decide (m.current e.question = some id)

theorem accepts_iff_allowed (h : History) (e : Event) :
    accepts (retain h) e = allowed e.question e.statement h := by
  rcases e with ⟨day, q, _ | id⟩
  · rfl
  · cases old : latest q h with
    | none => simp [accepts, retain, allowed, old, keepId]
    | some entry =>
      rcases entry with ⟨eid, d, query, _ | cited⟩ <;>
        simp [accepts, retain, allowed, old, keepId]

def update (m : Memory) (e : Event) : Memory :=
  if accepts m e then
    let id := match e.statement with
      | .keep => some m.nextId
      | .withdraw _ => none
    ⟨m.nextId + 1, fun q => if e.question = q then id else m.current q⟩
  else m

theorem retain_advance (h : History) (e : Event) :
    retain (advance h e) = update (retain h) e := by
  unfold advance file update
  rw [accepts_iff_allowed]
  cases ok : allowed e.question e.statement h with
  | false => rfl
  | true =>
    simp only [if_true, Option.getD_some, retain, List.length_cons]
    congr 1
    apply funext
    intro q
    by_cases same : e.question = q
    · cases e.statement <;> simp [latest, same, keepId]
    · simp [latest, same]

private theorem reads_stance (q : Question) (h : History) :
    ((retain h).current q).isSome = stands q h := by
  cases old : latest q h with
  | none => simp [retain, stands, old, keepId]
  | some entry =>
    rcases entry with ⟨id, d, p, _ | cited⟩ <;> simp [retain, stands, old, keepId]

def bothStand (take : Nat) (use : Use) (m : Memory) : Bool :=
  (m.current ⟨.liv, take, use⟩).isSome && (m.current ⟨.tom, take, use⟩).isSome

/-- Equal retained sheets agree on both endorsements after any finite list
of filings, including stale withdrawals and filings for other questions. -/
theorem equal_memory_preserves_future (take : Nat) (use : Use) {a b : History}
    (same : retain a = retain b) : EmbeddedLimits.FutureEq advance (joint take use) a b :=
  EmbeddedLimits.implemented_memory_preserves_future advance retain update
    (bothStand take use) (joint take use)
    (fun h => by simp [bothStand, joint, reads_stance]) retain_advance same

private def liv : Question := ⟨.liv, 7, .privateReview⟩
private def tom : Question := ⟨.tom, 7, .privateReview⟩
private def first : History := [⟨0, 1, liv, .keep⟩]
private def agreed : History := ⟨1, 1, tom, .keep⟩ :: first
private def one : History := ⟨2, 2, liv, .withdraw 0⟩ :: agreed
private def two : History := ⟨3, 2, tom, .withdraw 1⟩ :: one

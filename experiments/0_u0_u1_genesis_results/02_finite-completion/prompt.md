Start with the named local atlas packet. Read its terms, negative witnesses and missing-evidence warnings. Follow a shared term through one or two dependency edges. For a source dossier such as TFQ-0514, also read its own header and cited proof. State the revision, exact source span, participants, permitted observations or operations, and the question you are trying to answer. Give a worked positive case and the closest case that breaks the proposed inference. Return the proof, replay, counterexample or unresolved term that a second reader can actually inspect. Preserve each participant’s own words if the question concerns an encounter.

## 2. When has a finite Genesis run actually finished?

> **Packet DER-08.** Start with Reading L’s two data, an empty form table, and the sole pair already in the requirement store. Give one reader the task “find a fresh collapsed pair” and another “check every stored requirement.” Record their answers before a response. Perform the unary-mark response and ask both again. Try to use “the search stopped” as the premise of a completion rule for a finite search elsewhere in the corpus. Return the first counterexample and the additional conditions under which that rule can be proved.

With the pair already stored, the fresh-target search can have no move even while its one requirement is unsatisfied. Distinguish that outcome from a run stopped by a budget. In the terminal-separation argument check well-formedness, satisfaction of the stored requirements, and preservation across subsequent responses. DER-08’s stronger round bound uses per-step class-count growth; supplying a new instance of an existing form need not give that growth. [Closure example and proof](../paper/paper.md#closure) · [Stage 02 erasure example](../../../../dag/derivations/02_genesis/tfq_0385_rule_can_erase_separation.md) · [DER-08](../../../../dag/derivations/01_pregenesis/der_08_oq_05_rt_09_multi_round_closure.md)

## Material supplied to both readers

The guide is at 5f82485f643f6ed0be130d170f2d2ecac7887490. Repository excerpts below use 4b4a7047869b1e378c9a4c0eeb54175c83df56a5. Line ranges are one-based and inclusive. You may derive results from the supplied data. Distinguish your calculations from commands actually executed. Give your own answer; state any evidence still needed.

### Local atlas packet DER-08

{
  "question": "DER-08",
  "snapshot_revision": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
  "token_budget": 3000,
  "token_estimate_method": "max_words_x1.35_and_utf8_bytes_div4",
  "estimated_tokens_used": 2653,
  "budget_status": "COMPLETE_WITHIN_BUDGET",
  "included_result_cards": [
    {
      "result_id": "DER-08",
      "claim_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
      "inclusion_reason": "exact_match (result_id)",
      "code": "OQ-05-RT-09-MULTI-ROUND-CLOSURE",
      "title": "Quotient-Refinement Round Bound and Explicit-vs-Derived Accounting Gap (OQ-05 / RT-09)",
      "bucket": "DERIVED",
      "status_detail": "LEAN4_AND_RUST_VERIFIED",
      "effective_status": "ESTABLISHED",
      "verification_types": [
        "reported_by_source",
        "formally_checked"
      ],
      "tripartite_classification": "NON_PERFECTED",
      "human_reviewed": false,
      "statement": "On a fixed finite carrier of size n (r.data = n fixed), any QuotRefRun sequence whose transitions satisfy per-step class-count growth c + 1 <= c' satisfies c0 + m <= n and m <= n - 1 when 1 <= c0 (quotient_refinement_bound, quotient_refinement_from_one), strictly below the explicit pair-demand bound n*(n - 1)/2 for n >= 3 (explicit_pair_round_bound, strict_gap_for_n_ge_3). Includes an n = 3 fresh-form existence witness (rt09_fresh_form_strictly_refines_all_pairs) and preserves the existing-form re-collapse counterexample (rt09_unrequested_pair_recollapse_witness) where appending an instance of an existing form can re-collapse an unrequested pair; connected to general Regime4 transitions by DER-24.",
      "holds_on": [
        "S0_lean_core_host",
        "M2_indexed_context_family",
        "M3_step_history_dynamics"
      ],
      "defines_terms": [],
      "discharged_by": [],
      "inference_steps": [
        {
          "method": "lean4_constructive_derivation",
          "step_id": "step:DER-08:primary_derivation",
          "conclusion_id": "DER-08",
          "grouping_origin": "structural_dag_inferred",
          "applicable_terms": [
            "S0_lean_core_host",
            "M2_indexed_context_family",
            "M3_step_history_dynamics"
          ],
          "evidence_receipt": "dag/derivations/01_pregenesis/evidence/lean_receipts/minimal_separation_verification.json",
          "verification_type": "formally_checked",
          "conclusion_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
          "jointly_required_premises": [
            {
              "note": "Node DER-08 requires explicit admission(s) provided by OWE-01.",
              "edge_kind": "supplies_terms",
              "premise_id": "OWE-01",
              "premise_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
              "is_jointly_required": true
            },
            {
              "note": "Node DER-08 requires explicit admission(s) provided by OWE-04.",
              "edge_kind": "supplies_terms",
              "premise_id": "OWE-04",
              "premise_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
              "is_jointly_required": true
            },
            {
              "note": "Multi-round closure bounds and RT-09 re-collapse countermodel build on Regime4 Delta extensions.",
              "edge_kind": "derives",
              "premise_id": "DER-06",
              "premise_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
              "is_jointly_required": true
            },
            {
              "note": "Discharges OQ-05 general Regime4 transition-to-class-count growth bridge and RegimeRefinementRun4 round bound m <= r.data - 1.",
              "edge_kind": "derives",
              "premise_id": "DER-24",
              "premise_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
              "is_jointly_required": true
            }
          ]
        }
      ],
      "motivation_links": [],
      "lean_module": "MinimalSeparation",
      "lean_file": "lean4/MinimalSeparation.lean",
      "lean_theorems": [
        "explicit_pair_round_bound",
        "quotient_refinement_bound",
        "quotient_refinement_from_one",
        "strict_gap_for_n_ge_3",
        "n3_unary_splits_two_pairs",
        "rt09_unrequested_pair_recollapse_witness",
        "rt09_fresh_form_strictly_refines_all_pairs"
      ],
      "lean_receipt": "dag/derivations/01_pregenesis/evidence/lean_receipts/minimal_separation_verification.json",
      "rust_checks": [],
      "verification_mode": "NONE",
      "receipt_binding_scope": "LEAN_OR_PROSE_ONLY",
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
            11236,
            11236
          ],
          "source_path": "dag/derivation_dag.json",
          "source_blob_sha256": "b6fec73c6511a4a13fb042c6617a9dfc1c6e1435aa87085636f74571a036774a"
        }
      ],
      "negative_witnesses": [],
      "counterexamples_and_excluded_scope": [
        "Includes an n = 3 fresh-form existence witness (rt09_fresh_form_strictly_refines_all_pairs) and preserves the existing-form re-collapse counterexample (rt09_unrequested_pair_recollapse_witness) where appending an instance of an existing form can re-collapse an unrequested pair;"
      ],
      "subject_taxonomy": {
        "topic_review": "statement-reviewed",
        "claim_role": "bound",
        "descriptive_slug": "strict-partition-refinement-round-bound",
        "primary": "MSC2020 06: Order, lattices, ordered algebraic structures (order-theory)",
        "secondary": [
          "MSC2020 90C27: Combinatorial optimization (discrete-optimization)",
          "MSC2020 05A: Enumerative combinatorics (enumeration)"
        ],
        "rationale": "On a fixed n-element carrier every strict class-count increase spends one of the available increases. The explicit pair-demand count and re-collapse witness have separate terms."
      }
    },
    {
      "result_id": "DER-16419",
      "claim_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
      "inclusion_reason": "discharges OWE-3555",
      "code": "SHORTLIST-3579",
      "title": "Closed runs obey the pair-count bound",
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
      "statement": "From well-formed ordered duplicate-free initial requirements, closed runs keep the carrier unchanged and grow the requirement list by the number of rounds, preserving distinctness and order within each pair. Thus twice the sum of initial requirements and rounds is at most n(n−1).",
      "holds_on": [
        "S0_lean_core_host"
      ],
      "defines_terms": [],
      "discharged_by": [],
      "inference_steps": [
        {
          "method": "lean4_constructive_derivation",
          "step_id": "step:DER-16419:primary_derivation",
          "conclusion_id": "DER-16419",
          "grouping_origin": "declared_derivation",
          "applicable_terms": [
            "S0_lean_core_host"
          ],
          "evidence_receipt": "dag/derivations/integration/shortlist_44/evidence/source_layout/PresentationObligations.json",
          "verification_type": "formally_checked",
          "conclusion_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
          "jointly_required_premises": [
            {
              "note": "Supplies the repository verification host.",
              "edge_kind": "supplies_terms",
              "premise_id": "OWE-01",
              "premise_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
              "is_jointly_required": true
            }
          ]
        }
      ],
      "motivation_links": [],
      "lean_module": "Reasoning.PresentationObligations",
      "lean_file": "lean4/Reasoning/PresentationObligations.lean",
      "lean_theorems": [
        "closedRun_round_bound",
        "closedRun_reqs_nodup",
        "closedRun_reqs_wf",
        "closedRun_reqs_length",
        "closedRun_data_eq"
      ],
      "lean_receipt": "dag/derivations/integration/shortlist_44/evidence/source_layout/PresentationObligations.json",
      "rust_checks": [
        "code/rust/checks/checks_g05/tests/test_grade_one_pairs.rs"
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
            145062,
            145062
          ],
          "source_path": "dag/derivation_dag.json",
          "source_blob_sha256": "b6fec73c6511a4a13fb042c6617a9dfc1c6e1435aa87085636f74571a036774a"
        }
      ],
      "negative_witnesses": [],
      "counterexamples_and_excluded_scope": [],
      "subject_taxonomy": {
        "topic_review": "statement-reviewed",
        "claim_role": "bound",
        "descriptive_slug": "closed-run-pair-count",
        "primary": "MSC2020 05A: Enumerative combinatorics (enumeration)",
        "secondary": [
          "MSC2020 68Q45: Formal languages and automata (finite-state-behavior)"
        ],
        "rationale": "Closed runs use the fixed carrier and add only the stated well-formed requirements."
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
    ],
    "M3_step_history_dynamics": [
      {
        "title": "Post-Seal Unfreezing Mechanisms: Multiplicity, Indexed Family, or Dynamics (M1-M3)",
        "statement": "Because S2Bool has exactly two elements and C2 has one non-identity involution, any post-seal growth beyond cardinality 2 requires choosing at least one unfreezing mechanism: carrier multiplicity |alpha| >= 3 (M1), an indexed family of regimes/contexts (M2), or an external step/history index (M3).",
        "supplier_id": "OWE-04",
        "status_detail": "UNFREEZING_CHOICE"
      }
    ],
    "M2_indexed_context_family": [
      {
        "title": "Post-Seal Unfreezing Mechanisms: Multiplicity, Indexed Family, or Dynamics (M1-M3)",
        "statement": "Because S2Bool has exactly two elements and C2 has one non-identity involution, any post-seal growth beyond cardinality 2 requires choosing at least one unfreezing mechanism: carrier multiplicity |alpha| >= 3 (M1), an indexed family of regimes/contexts (M2), or an external step/history index (M3).",
        "supplier_id": "OWE-04",
        "status_detail": "UNFREEZING_CHOICE"
      }
    ]
  },
  "included_dependencies": [
    {
      "from": "OWE-01",
      "to": "DER-08",
      "kind": "supplies_terms",
      "note": "Node DER-08 requires explicit admission(s) provided by OWE-01."
    },
    {
      "from": "OWE-04",
      "to": "DER-08",
      "kind": "supplies_terms",
      "note": "Node DER-08 requires explicit admission(s) provided by OWE-04."
    },
    {
      "from": "DER-06",
      "to": "DER-08",
      "kind": "derives",
      "note": "Multi-round closure bounds and RT-09 re-collapse countermodel build on Regime4 Delta extensions."
    },
    {
      "from": "DER-24",
      "to": "DER-08",
      "kind": "derives",
      "note": "Discharges OQ-05 general Regime4 transition-to-class-count growth bridge and RegimeRefinementRun4 round bound m <= r.data - 1."
    },
    {
      "from": "OWE-01",
      "to": "DER-16419",
      "kind": "supplies_terms",
      "note": "Supplies the repository verification host."
    }
  ],
  "included_passages": [],
  "missing_evidence_warnings": [
    "DER-08 (OQ-05-RT-09-MULTI-ROUND-CLOSURE): Lean 4 proof verified (MinimalSeparation), but no native Rust check is registered.",
    "DER-16419 (SHORTLIST-3579): Lean 4 proof verified (Reasoning.PresentationObligations); Rust check registered but lacks a current execution receipt."
  ],
  "omitted_count": 0,
  "omitted_by_budget": []
}

### Depth-two term cluster for DER-08

{"root_result_id": "DER-08", "snapshot_revision": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4", "shared_terms": ["M2_indexed_context_family", "M3_step_history_dynamics", "S0_lean_core_host"], "nodes": [{"result_id": "DER-08", "title": "Quotient-Refinement Round Bound and Explicit-vs-Derived Accounting Gap (OQ-05 / RT-09)", "bucket": "DERIVED", "status_detail": "LEAN4_AND_RUST_VERIFIED", "effective_status": "ESTABLISHED", "holds_on": ["S0_lean_core_host", "M2_indexed_context_family", "M3_step_history_dynamics"], "discharged_by": [], "primary_subject_code": "06", "descriptive_slug": "strict-partition-refinement-round-bound"}, {"result_id": "DER-24", "title": "General Regime4 Transition-to-Class-Count Growth Bridge and Fresh-Unary Refinement Bound (OQ-05 / RT-09)", "bucket": "DERIVED", "status_detail": "LEAN4_AND_RUST_VERIFIED", "effective_status": "ESTABLISHED", "holds_on": ["S0_lean_core_host", "M2_indexed_context_family", "M3_step_history_dynamics"], "discharged_by": [], "primary_subject_code": "06", "descriptive_slug": "class-count-growth-and-fresh-unary-refinement"}], "edges": [{"from": "DER-24", "to": "DER-08", "kind": "derives", "note": "Discharges OQ-05 general Regime4 transition-to-class-count growth bridge and RegimeRefinementRun4 round bound m <= r.data - 1."}]}

### atlas/archive/000_genesis/paper/paper.md lines 61–86


A context chooses a form and fills each slot with a datum or a hole, using at least one hole. Plugging a datum fills all holes with that datum. Its profile consists of the contexts whose filled tuples are derivable. Two data separate if some context accepts one and rejects the other. For a form of arity $a$ over $n$ data there are $(n+1)^a-n^a$ contexts. Count all slot fillings, subtract the hole-free ones, then sum over the forms. With no selective instances, an all-tuples rule treats every plugging alike. Increasing the carrier alone can leave every profile equal. [Context enumeration](../003_u1_genesis/lean4/Paper.lean) · [Source observation semantics](../003_u1_genesis/lean4/Derivation/ObsDescent.lean)

Now try the two challenge sheets. Reading L initially treats the supplied token as outside the regime and later challenges the pair 0 and 1 among two data. Reading F initially keeps that token as datum 0 and challenges 1 and 2 among three. Both challenge states have no forms, instances or uniform rules. A response is an ordered list drawn from four allowed items. It may add a datum, a form, an instance or a uniform rule. It must apply successfully, separate the target and preserve each earlier requirement.

Count one unit per item. With zero items the profiles agree. One datum or one form leaves the instance set empty. One instance or uniform rule cannot use a form from the empty form table. Two items succeed. Add a unary form, then one instance at a demanded endpoint. Plug each endpoint into the unary hole. Only the marked one is accepted. This proves the minimum of **two items for these challenges over this response grammar**. The order matters. The edition's three-act Lean exercise lets you reverse the order and prove the result fails. The original four-item theorem has separate owners for the lower and upper bounds. [Original L proof](../003_u1_genesis/lean4/Derivation/Minimality.lean) · [Original F proof](../003_u1_genesis/lean4/Derivation/MinimalityF.lean) · [Three-act exercise](../lean4/FiniteGenesis.lean)

Under this item cost, a repeated-endpoint instance of a fresh $k$-ary form also works in L for every positive $k$. Isomorphism preserves arity, so infinitely many inequivalent minima remain. The bounded census restricted to arity at most two found six successful deltas in three classes for L and ten in five for F. Refine the cost lexicographically by the sum of the arities of new forms. The optimum is now ($2,1$) in each reading. Up to the declared isomorphism there is one unary class. Marking the unrequired datum in F would leave its required pair collapsed. The cost order explains why a single answer can emerge from a family of ties. [Genesis claims 007 and 008](paper_claim_ledger.md#wdp-p000-007)

<a id="closure"></a>

## 4. When the finite process stops

There are two questions at closure. **How many fresh rounds fit?** Fix a well-formed regime on $n$ data and a duplicate-free store $Q_0$ of well-formed unordered pairs. Each successful round adds one fresh pair. Its response preserves earlier separations and adds no data. After $m$ rounds, $|Q_0|+m$ pairs occupy at most $n(n-1)/2$ places. Hence $2(|Q_0|+m)\le n(n-1)$. This count only uses the size and growth of the store. [Round bound](../003_u1_genesis/lean4/Derivation/Rounds.lean)

**What has been separated when the run stops?** Start this process with every pair in $Q_0$ already separated. That is the handover from the initial challenge in §3: first carry out the successful response to its stored pair. Preserving responses keep the existing requirements satisfied. Any still-collapsed pair must then be fresh, and a fresh unary mark at one endpoint can separate it while preserving earlier separations. An unguarded maximal run under this policy therefore ends with every distinct pair separated. The source theorem takes well-formedness, satisfaction of every stored requirement and the terminal condition as separate arguments. [Progress construction](../003_u1_genesis/lean4/Derivation/Progress.lean) · [Terminal separation](../003_u1_genesis/lean4/Paper.lean#L164-L180)

Try the initial Reading L challenge *before* that first response. In `R2L` the store already contains the sole pair $(0,1)$, and the form table is empty. Both profiles are empty. There is no fresh target for a first closure round, so the empty fresh-target run is maximal while the stored pair is unresolved. The count still gives $2(1+0)=2$. A search budget introduces a separate reason for a run to stop. [R2L and well-formedness](../003_u1_genesis/lean4/Derivation/Basic.lean#L208-L212) · [Collapse](../003_u1_genesis/lean4/Derivation/Inertia.lean#L50-L51) · [Executable counterexample](../code/tests/test_eschaton.py)

Test the preservation clause. Take one unary form, two data and just the instance on the first datum. Its hole distinguishes the pair. Add the rule declaring all instances of that form valid. Both data now pass the test. The store grew while its old distinction disappeared. Monotonicity of a count does not settle monotonicity of what an observer can distinguish.

The second continuation tried 144 engines from each reading under explicit limits on response size, arity, data, rounds and search nodes. The archived account reports 288 runs and twelve decided FORCED census rows. In the cumulative dynamics, a step changing the regime strictly increases the total number of stored elements. A run cannot cycle back to a regime it has left. A fixed carrier and a policy can thus explain termination. At its endpoint an additional demand or carrier extension still needs a source. The historical closeout left the original seed completion gate unsatisfied. [Continuation record](../003_u1_genesis/docs/sources/continuation.txt) · [Closeout](../003_u1_genesis/docs/sources/closeout.txt)


<a id="stages"></a>


### atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation/Basic.lean lines 197–217

imposed requirement separated. -/
def validResponse (r : Regime) (i j : Nat) (δ : List Item) : Prop :=
  ∃ s, applyDelta r δ = some s ∧ separable s i j ∧
    ∀ q ∈ r.reqs, separable s q.1 q.2

/-! ## The Challenge 3 regimes

Reading L: only explicit retention admits; two data, no forms, no
instances, the imposed requirement.  Reading F: the initial inscription is
admitted at genesis; three data. -/

def R2L : Regime := ⟨2, [], [], [], [(0, 1)]⟩
def R2F : Regime := ⟨3, [], [], [], [(1, 2)]⟩

theorem R2L_wf : R2L.wf := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [R2L]

theorem R2F_wf : R2F.wf := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [R2F]

end Derivation

### atlas/archive/000_genesis/003_u1_genesis/lean4/Paper.lean lines 148–182

    (contextWords n k).length + n ^ k = (n + 1) ^ k := by
  induction k with
  | zero => simp [contextWords]
  | succ k ih =>
      simp only [contextWords, List.length_append, List.length_map, fixedWords_length]
      simp only [List.length_flatMap, List.length_map]
      rw [sum_map_constant, List.length_range]
      rw [Nat.pow_succ, Nat.pow_succ, ← ih]
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      omega

theorem contextWords_length (n k : Nat) :
    (contextWords n k).length = (n + 1) ^ k - n ^ k := by
  have h := contextWords_count_partition n k
  omega

-- A terminal endpoint of the unguarded policy cannot contain an unresolved
-- pair: this discharges the no-dead-end part separately from the run bound.
def PolicyTerminal (r : Derivation.Regime) : Prop :=
  ∀ i j, i < j → j < r.data → ¬ Derivation.separable r i j →
    ¬ ∃ delta, Derivation.validResponse r i j delta

theorem policy_terminal_separates (r : Derivation.Regime) (hwf : r.wf)
    (hreqs : ∀ q ∈ r.reqs, Derivation.separable r q.1 q.2)
    (terminal : PolicyTerminal r) :
    ∀ i j, i < j → j < r.data → Derivation.separable r i j := by
  intro i j hij hj
  classical
  apply Classical.byContradiction
  intro unresolved
  apply terminal i j hij hj unresolved
  exact ⟨_, Derivation.mark_progress r hwf i j (Nat.lt_trans hij hj) hj
    (Nat.ne_of_lt hij) hreqs⟩

end GenesisPaper

### dag/derivations/02_genesis/tfq_0385_rule_can_erase_separation.md lines 1–44

# [TFQ-0385] rule-can-erase-separation

> **Stage**: `GENESIS` | **Status**: `OPEN_OBLIGATION`  
> **UUID**: `9fb0a8eb-90af-5459-9ec5-6a157e3e6260`  
> **Parent Derivation**: [TFQ-0384](tfq_0384_cumulative_count_no_return.md)

---

## 1. Abstract & Formal Statement

Ledger row WDP-P000-017 records a counterexample: adding an admitted uniform rule can erase a prior separation. The row names two data, one unary instance on the first, then AdmitRuleAll of index 0, and says raw admission does not enforce requirement-preserving acceptance. The reproducing test was not opened. Genesis paper.md section 8 is the heading for closure. The finite statement still required is that this two-data history remains a visible counterexample beside the no-return count, so a later admission API cannot treat every admitted rule as separation-preserving.

### Governing Obligation
Admitting a uniform rule on two data can erase a prior separation, so raw admission is not requirement-preserving acceptance.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/UniformRuleErasesSeparation.lean`](../../../lean4/UniformRuleErasesSeparation.lean) records two data, one unary instance on datum 0, and the class count falling from 2 to 1 when the uniform rule on form 0 is added. The node stays OPEN.
- The opened fragments Inertia.lean and Run.lean are not cited for this counterexample.

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- [`absent: no local rust twin located for atlas/archive/000_genesis/003_u1_genesis/code/rust/src/imposition.rs`](../../code/rust/src/)
- [`absent: missing obligation: imposition.rs must be able to show a rule that drops a prior separation`](../../code/rust/src/)

---

## 4. Downstream Derivations (Outgoing DAG Links)

*None (Leaf or Terminal derivation in current tree)*

---

## 5. Audit Trail & Primary Source Lineage

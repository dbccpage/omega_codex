Start with the named local atlas packet. Read its terms, negative witnesses and missing-evidence warnings. Follow a shared term through one or two dependency edges. For a source dossier such as TFQ-0514, also read its own header and cited proof. State the revision, exact source span, participants, permitted observations or operations, and the question you are trying to answer. Give a worked positive case and the closest case that breaks the proposed inference. Return the proof, replay, counterexample or unresolved term that a second reader can actually inspect. Preserve each participant’s own words if the question concerns an encounter.

## 3. What would force one more glyph?

> **Packet DER-07, then TFQ-0514.** Start with the alphabet containing only `a`. Require three distinguishable reports, each exactly one glyph. Give the least-cost working extension and rule out every cheaper inventory. Repeat with complete words and a reader who can count their lengths. Then take the actual S(2) to S(3) separation and specify an encoding for its unary form and instance. Return two ledgers, one counting admitted items in the response grammar and one counting fresh glyph types in your encoding. State what remains to prove if you claim a positive glyph increment.

The first two minima supply controls: two new glyph types for the one-glyph report, zero with `a`, `aa`, `aaa` and the length reader. The archived S(3) minimum of two counts items in a four-item response grammar. A failed spelling of one construction does not exclude other permitted encodings. Show where the reader learns a word boundary or a new operation, and charge it under the declared cost if that convention has a price. [Original counting question](sn_mssn_witness_tower.md#the-next-open-bridge) · [S(n) grammar guide](../../../../education/002_sn/grammar/sn_guide.md) · [Cost dossier](../../../../dag/derivations/05_mssn_sn/tfq_0514_sn3_cost_two_unary_mark.md)

## Material supplied to both readers

The guide is at 5f82485f643f6ed0be130d170f2d2ecac7887490. Repository excerpts below use 4b4a7047869b1e378c9a4c0eeb54175c83df56a5. Line ranges are one-based and inclusive. You may derive results from the supplied data. Distinguish your calculations from commands actually executed. Give your own answer; state any evidence still needed.

### Local atlas packet DER-07

{
  "question": "DER-07",
  "snapshot_revision": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
  "token_budget": 3000,
  "token_estimate_method": "max_words_x1.35_and_utf8_bytes_div4",
  "estimated_tokens_used": 1576,
  "budget_status": "COMPLETE_WITHIN_BUDGET",
  "included_result_cards": [
    {
      "result_id": "DER-07",
      "claim_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
      "inclusion_reason": "exact_match (result_id)",
      "code": "OQ-04-RT-01-ARITY-COST-UNIQUENESS",
      "title": "Unary Separator Uniqueness at Cost 2 and Zero-Unary-Weight Three-Item Countermodel (OQ-04 / RT-01)",
      "bucket": "DERIVED",
      "status_detail": "LEAN4_AND_RUST_VERIFIED",
      "effective_status": "ESTABLISHED",
      "verification_types": [
        "reported_by_source",
        "formally_checked"
      ],
      "tripartite_classification": "NON_PERFECTED",
      "human_reviewed": false,
      "statement": "For any arity weight phi : Nat -> Nat with phi(1) >= 1 and phi(1) < phi(k) for all k >= 2, no response list of total cost <= 1 separates (0, 1) from R2L4, and among 2-item responses [a, b] (mu1 = 2) with phiSum4 phi [a, b] <= phi(1), the unary separator U0_4 (and U0F_4) is unique up to regime isomorphism (OQ-04); if phi(1) = 0 is allowed without fixing response length to 2, the 3-item response [newForm 1, newForm 1, newInst 0 [0]] separates (0, 1) on R2L4 at phiSum4 = 0 with 2 forms instead of 1 (RT-01).",
      "holds_on": [
        "S0_lean_core_host",
        "S5_additive_cost_target"
      ],
      "defines_terms": [],
      "discharged_by": [],
      "inference_steps": [
        {
          "method": "lean4_constructive_derivation",
          "step_id": "step:DER-07:primary_derivation",
          "conclusion_id": "DER-07",
          "grouping_origin": "structural_dag_inferred",
          "applicable_terms": [
            "S0_lean_core_host",
            "S5_additive_cost_target"
          ],
          "evidence_receipt": "dag/derivations/01_pregenesis/evidence/lean_receipts/minimal_separation_verification.json",
          "verification_type": "formally_checked",
          "conclusion_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
          "jointly_required_premises": [
            {
              "note": "Node DER-07 requires explicit admission(s) provided by OWE-01.",
              "edge_kind": "supplies_terms",
              "premise_id": "OWE-01",
              "premise_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
              "is_jointly_required": true
            },
            {
              "note": "Node DER-07 requires explicit admission(s) provided by OWE-03.",
              "edge_kind": "supplies_terms",
              "premise_id": "OWE-03",
              "premise_version": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4",
              "is_jointly_required": true
            },
            {
              "note": "Binary arity weight uniqueness mu(2) = 1 and RT-01 scope countermodel build on Regime4 separation.",
              "edge_kind": "derives",
              "premise_id": "DER-06",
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
        "cost1_insufficient_general",
        "genesis_mark_not_separable4",
        "mu2_unique_general",
        "mu2_unique_F_general",
        "phiLinear4_strict",
        "pow_pos_of_pos4",
        "phiSingleHole4_strict",
        "pow_succ_gap4",
        "phiMultiHole4_strict",
        "rt01_zero_unary_weight_three_item_countermodel"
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
            11191,
            11191
          ],
          "source_path": "dag/derivation_dag.json",
          "source_blob_sha256": "b6fec73c6511a4a13fb042c6617a9dfc1c6e1435aa87085636f74571a036774a"
        }
      ],
      "negative_witnesses": [],
      "counterexamples_and_excluded_scope": [
        "For any arity weight phi : Nat -> Nat with phi(1) >= 1 and phi(1) < phi(k) for all k >= 2, no response list of total cost <= 1 separates (0, 1) from R2L4, and among 2-item responses [a, b] (mu1 = 2) with phiSum4 phi [a, b] <= phi(1), the unary separator U0_4 (and U0F_4) is unique up to regime isomorphism (OQ-04);"
      ],
      "subject_taxonomy": {
        "topic_review": "statement-reviewed",
        "claim_role": "characterization",
        "descriptive_slug": "unary-separation-under-arity-tariff",
        "primary": "MSC2020 90C27: Combinatorial optimization (discrete-optimization)",
        "secondary": [
          "MSC2020 08A02: Relational systems, laws of composition (relational-structures)"
        ],
        "rationale": "The comparison uses separating response lists and the supplied arity tariff. Relaxing the unary price gives the stated three-item competitor."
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
    "S5_additive_cost_target": [
      {
        "title": "Symmetry Extension, Composition Law, Retention Axis, and Cost Target Admissions (S2-S5)",
        "statement": "Extending directed difference D2 to symmetric apartness S2 (S2), equipping endomorphisms with composition (S3), adding a state retention bit (S4), and pricing arity or cochain defects via an additive norm (S5) are explicit structural admissions. The symmetry extension is specific to the oriented comparison. For R1’s U0, symmetry follows from the partner law (DER-800). The composition, retention and cost admissions concern later rungs.",
        "supplier_id": "OWE-03",
        "status_detail": "SUPPLIED_HOST_TERMS"
      }
    ]
  },
  "included_dependencies": [
    {
      "from": "OWE-01",
      "to": "DER-07",
      "kind": "supplies_terms",
      "note": "Node DER-07 requires explicit admission(s) provided by OWE-01."
    },
    {
      "from": "OWE-03",
      "to": "DER-07",
      "kind": "supplies_terms",
      "note": "Node DER-07 requires explicit admission(s) provided by OWE-03."
    },
    {
      "from": "DER-06",
      "to": "DER-07",
      "kind": "derives",
      "note": "Binary arity weight uniqueness mu(2) = 1 and RT-01 scope countermodel build on Regime4 separation."
    }
  ],
  "included_passages": [],
  "missing_evidence_warnings": [
    "DER-07 (OQ-04-RT-01-ARITY-COST-UNIQUENESS): Lean 4 proof verified (MinimalSeparation), but no native Rust check is registered."
  ],
  "omitted_count": 0,
  "omitted_by_budget": []
}

### Depth-two term cluster for DER-07

{"root_result_id": "DER-07", "snapshot_revision": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4", "shared_terms": ["S0_lean_core_host"], "nodes": [{"result_id": "DER-07", "title": "Unary Separator Uniqueness at Cost 2 and Zero-Unary-Weight Three-Item Countermodel (OQ-04 / RT-01)", "bucket": "DERIVED", "status_detail": "LEAN4_AND_RUST_VERIFIED", "effective_status": "ESTABLISHED", "holds_on": ["S0_lean_core_host", "S5_additive_cost_target"], "discharged_by": [], "primary_subject_code": "90C27", "descriptive_slug": "unary-separation-under-arity-tariff"}, {"result_id": "DER-02", "title": "Two-Position Relation Census, C2 Torsor Displacement, and Closure/Merger Algebra", "bucket": "DERIVED", "status_detail": "LEAN4_AND_RUST_VERIFIED", "effective_status": "ESTABLISHED", "holds_on": ["S0_lean_core_host", "S1_off_diagonal_pair_witness", "S2_symmetric_closure", "S3_endomorphism_composition"], "discharged_by": [], "primary_subject_code": "20", "descriptive_slug": "two-position-torsor"}, {"result_id": "DER-05", "title": "Kernel Zero-Equivalence, Residual Quotient Factorization, and Boundary Non-Determination", "bucket": "DERIVED", "status_detail": "LEAN4_AND_RUST_VERIFIED", "effective_status": "ESTABLISHED", "holds_on": ["S0_lean_core_host", "M2_indexed_context_family"], "discharged_by": [], "primary_subject_code": "08A02", "descriptive_slug": "observation-kernel-quotient"}, {"result_id": "DER-06", "title": "Pruned 4-Tuple Regime4, Mention Irrelevance, Permutation Invariance, and Kernel Bridge", "bucket": "DERIVED", "status_detail": "LEAN4_AND_RUST_VERIFIED", "effective_status": "ESTABLISHED", "holds_on": ["S0_lean_core_host", "M2_indexed_context_family"], "discharged_by": [], "primary_subject_code": "08A02", "descriptive_slug": "four-field-separation-and-joint-kernel"}, {"result_id": "OWE-01", "title": "Constructive Type-Theoretic Host Substrate (S0)", "bucket": "OWED", "status_detail": "SUPPLIED_HOST_TERMS", "effective_status": "SUPPLIED_TERMS", "holds_on": ["S0_lean_core_host"], "discharged_by": [], "primary_subject_code": "03B38", "descriptive_slug": "lean-foundation-host"}], "edges": [{"from": "OWE-01", "to": "DER-07", "kind": "supplies_terms", "note": "Node DER-07 requires explicit admission(s) provided by OWE-01."}, {"from": "DER-06", "to": "DER-07", "kind": "derives", "note": "Binary arity weight uniqueness mu(2) = 1 and RT-01 scope countermodel build on Regime4 separation."}, {"from": "OWE-01", "to": "DER-06", "kind": "supplies_terms", "note": "Node DER-06 requires explicit admission(s) provided by OWE-01."}, {"from": "DER-05", "to": "DER-06", "kind": "derives", "note": "MinimalSeparation imports ZeroEquivalence and bridges collapsed4 to Kernel/ResidualQuotient."}, {"from": "DER-02", "to": "DER-06", "kind": "derives", "note": "MinimalSeparation imports TorsorAndOperations for two-position separation."}]}

### atlas/archive/000_genesis/docs/sn_mssn_witness_tower.md lines 13–46

## Count the glyphs in a run

Fix what counts as one primitive glyph, which inscriptions the parties can read, and which operations they may use. Write $G_n$ for the inventory of distinct glyph types at $S(n)$ and $g(n)=|G_n|$. Genesis supplies $g_0$ starting glyphs. Try the demand with the existing language first. If an old inscription removes the obstruction or builds the required structure, record the witness at the current stage. Only a forced enlargement advances $n$. With earlier glyphs retained, the count after $m$ enlargements is

$$
g(m)=g_0+\sum_{i=1}^{m}k_i,\qquad k_i\ge 1.
$$

One enlargement may add several glyphs. To earn an increment of $k_i$, name the required distinction or construction, exhibit a working spelling with $k_i$ fresh glyph types, and show why **every permitted response with fewer** fails. Carry forward the old readings the parties agreed to preserve. Equally small repairs can enable different later operations. A common sequence across runs requires a rule selecting the repairs or a proof that their counts agree. [Stage design rules](../../../../dag/derivations/05_mssn_sn/tfq_0510_sn_two_boxed_laws.md) · [Minimum-lift terms](../paper/paper_claim_ledger.md#wdp-p001-015)

Carroll’s counting example starts a run with only `a` available to convey answers. The receiver must distinguish three outcomes. If each report must be exactly one glyph, two types can carry at most two answers. The reports `a`, `b`, `c` attain three. **One enlargement adds two glyphs, so S(1) has three.** Now allow words with a known end and let the receiver distinguish `a`, `aa`, `aaa` by length. All three outcomes can be reported at S(0) with the original glyph. In this example the MSS `word` start accepts those spellings and the task supplies the length reader. The run restricts its available glyphs to `a` initially. The published grammar supplies 36 possible word characters. For the S(n) flat presentation, even bare `a` fails at `sn_presentation`. [Word grammar](../../../../education/003_mssn/grammar/mssn.ebnf) · [S(n) case SN_016](../../../../education/002_sn/grammar/sn_conformance_cases.json)

The historical dossiers also use S(0)–S(6) as names for challenge presentations. Matching such a label to a forced glyph enlargement requires a separate witness. In one Lean model, the declared carrier sizes through stage six are 0, 1, 2, 2, 4, 5, 6. Its active-demand counts are 0, 1, 1, 1, 0, 1, 1. The historical MSS catalogue numbers 101 proposed capabilities from MSS-0 to MSS-100 and records zero licensed lifts. Each of these tables has a known unit. A general glyph tally $g(m)$ remains open. [Lean tables](../001_pregenesis_mssn/lean4/SnCarrier.lean) · [MSS catalogue and lift terms](../../../../dag/derivations/05_mssn_sn/tfq_0529_mssn_ascent_triad.md)

## A later question about retaining an answer

Let $q(x)$ be the report one party gives another and $f(x)$ the answer the recipient needs. The recipient can recover the answer for every realized report exactly when

$$
q(x)=q(y)\ \Longrightarrow\ f(x)=f(y).
$$

Necessity follows by applying the same reader to the same report. For sufficiency, assign each realized report its common answer. A pair with equal reports and different answers is a witness that this handover fails. A successful handover can discard almost everything about $x$ if it preserves the distinctions that matter to $f$. The criterion is ordinary mathematical factorization. Carroll’s use of it pairs a demand for more expressive power with a test for when information can safely be discarded. [Lean existence and uniqueness on the realized image](../002_sn_mssn/lean4/Paper001.lean#L531-L552)

In one finite repair class we can answer “how much more?” exactly. Keep $q$, add one tag $t(x)$, and let the reader see $(q(x),t(x))$. Allow arbitrary tag assignments on a finite nonempty source. Within each report, count the different required answers. Let $K$ be the largest such count. A report with $K$ answers forces at least $K$ tag values. Conversely, number the answers separately within each report, reusing the same $K$ labels across reports. The pair now determines the answer. $K=1$ needs no extra information. With an existing binary alphabet and fixed-width tags the cost is $\lceil\log_2 K\rceil$ slots. Converting tag values or slots to fresh glyphs requires the chosen spelling rules. This specializes the conflict-graph coloring result to a single total question. [Finite coloring interpretation](../../../../education/002_sn/sn.md) · [Small exhaustive checks](../code/tests/test_witness_tower.py)

## What the early Genesis stages establish

- **S(3), ordinary separation.** Reading L has the demanded data $a,b$. Reading F also retains a third datum. Both start with no forms or instances. In the four-item response grammar, one fresh unary form and one fact marking $a$ distinguish the pair. No single allowed item can do so. The cost is two items, or $(2,1)$ when new-form arity breaks ties. A glyph tally additionally needs a spelling for forms and facts. [Source proofs and terms](../paper/paper.md#finite-genesis)
- **S(3), every positive arity.** A two-item repair consists of one new form and one ordered tuple. It separates the endpoints exactly when the tuple mentions one of them. Put a hole at such an occurrence and hold the other slots fixed. Exchanging $a,b$ pairs up all successful tuples without a fixed point. At arity $k\ge1$, L has $2^{k-1}$ classes, and F has $(3^k-1)/2$ because the all-third-datum tuple fails. This counts classes at each fixed arity for the unordered target. At arities one and two together the original enumerator gives three classes for L and five for F. [Genesis enumerator](../003_u1_genesis/code/derivation/engine.py) · [Orbit replay through arity eight](../code/tests/test_witness_tower.py)
- **S(3), with endpoint symmetry required.** Require the final facts to be invariant under exchanging $a,b$, keeping form names and any third datum fixed. Every successful two-item repair moves its only fact under that exchange. Three items suffice with a binary form $E$ and the facts $E(a,b),E(b,a)$. With reference $a$ fixed, $E(\square,a)$ rejects $a$ and accepts $b$. Any exchange-invariant collection of unary facts treats the two alike. The refined minimum is therefore $(3,2)$ in L and F. Symmetry concerns the final facts. An ordered construction history can still record which fact came first. [Endpoint record](../../../../dag/derivations/05_mssn_sn/tfq_0515_sn_endpoint_lemma.md) · [Executable comparisons](../code/tests/test_witness_tower.py)
- **S(4), closing a fixed supply of data.** Suppose previously stored requirements are satisfied. Choose a collapsed pair and mark one endpoint using a *fresh* unary form with just that one instance. This splits exactly one profile class in two and preserves each earlier distinction. Starting with $n$ data in $c$ classes, this policy takes exactly $n-c$ successful rounds to separate all pairs. After the ordinary S(3) repair this is zero further rounds in L and one in F. In unrepaired L the sole pair is already stored and still collapsed. A scheduler restricted to fresh pairs has no move. The general round bound and this policy-specific equality answer different questions. [Closure proof and counterexample](../paper/paper.md#closure)

## Where the witness travels

### dag/derivations/05_mssn_sn/tfq_0514_sn3_cost_two_unary_mark.md lines 1–48

# [TFQ-0514] sn3-cost-two-unary-mark

> **Stage**: `MSSN_SN` | **Status**: `SOURCE_RECORD`  
> **UUID**: `b6c3cbd8-ff69-500b-933a-29bcc3cbf6a1`  
> **Parent Derivation**: [TFQ-0513](tfq_0513_sn2_opaque_collapse.md)

> The status above is TFQM’s source classification. [Omega migration record](../integration/tfqm/stage_05_records.md)

---

## 1. Abstract & Formal Statement

[Eschaton claim WDP-P000-007](../../../atlas/archive/000_genesis/paper/paper_claim_ledger.md#wdp-p000-007).

S(3) requires the admitted opaque data <a> and <ab> to be separated, starting from a form-less, instance-less regime and counting each admitted item once. No response of at most one item separates the pair (cost1_insufficient_general), and one new unary form with one instance at a demanded endpoint does, so the minimum item count is 2 in both readings. Under item count the minima tie: at max_items 2 and max_arity 2 reading L has 6 valid deltas in 3 classes (unary mark, binary link, binary self-loop) and reading F has 10 in 5, and in reading L the tie class over all arities is countably infinite. Under the lexicographic cost mu2 = (items, new-form arity sum) the unique minimum up to source isomorphism is the unary mark (2,1), in reading L (mu2_unique) and reading F (mu2_unique_F).

### Governing Obligation
Show that no response of at most one item separates the pair and that every valid two-item response with new-form arity sum at most 1 is isomorphic to the unary mark, and keep the binary edge out of the minimizer.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `Declared response grammar NewDatum, NewForm, NewInst, NewRuleAll and the costs mu1 and mu2 of the sealed Genesis account (assumption)`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> The mu2 minimizer is a unary mark, not a binary edge: a binary link is one of the tied mu1 responses and an edge reading is an additional interpretation. S3Separation.cost_floor in sn_core.py is a fixture parameter, and testing that it equals 2 does not reprove minimality; the cost belongs to this item grammar only.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/Imported/GenesisDerivation/Derivation/Minimality.lean::cost1_insufficient_general`](../../../atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation/Minimality.lean)
- [`lean4/Imported/GenesisDerivation/Derivation/Minimality.lean::mu2_unique`](../../../atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation/Minimality.lean)
- [`lean4/Imported/GenesisDerivation/Derivation/MinimalityF.lean::mu2_unique_F`](../../../atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation/MinimalityF.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- [`atlas/archive/000_genesis/003_u1_genesis/code/rust/src/minima.rs::min_responses`](../../../atlas/archive/000_genesis/003_u1_genesis/code/rust/src/minima.rs)

---


### education/002_sn/reading_guide.md lines 1–47

# Reading S(n): stages, survivors and realizations

AuthorityEffect: None. S(n) numbers derivational stages. It does not number
simplex dimensions, physical dimensions or entries in the MSS verification atlas.

Start with the seven [core pages](levels/level_00_ground.md) and read them in
order; the former core-stage lesson tree was retired on 2026-10-06. At each transition,
identify the actual unresolved challenge, the admitted response and its
preservation obligations. A mathematical realization has no authority to
admit a successor stage.

## Keep the two ledgers separate

The native core's active-obstruction counts are `(0,1,1,1,0,1,1)`.
They count unresolved receipts W, not all retained historical receipts H.
For example, [S(4)](levels/level_04_simplex_graph_expansions.md) closes the orbit requirement:
W is empty and s=0. H still records the separation and closure certificates.
Deleting those certificates to make H empty would lose provenance.

Distinguish also an ordered replay history (replay log) from the persistent history ledger H.
A replay log preserves temporal order and event multiplicity; H is the deduplicated set
of valid historical certificates and receipts emitted up to stage n.

## Separate inscription from admission

- `<>` is one opaque presentation lexeme, two ASCII bytes, and zero admitted carrier elements ($|V_0| = 0$).
- `<a>` records a single mark, but does not alone force carrier admission ($|V_1| = 1$ requires an explicit consumer or retention receipt).
- In Genesis, `<ab>` is one opaque token. The local S(n) grammar interprets the same spelling as two glyphs; use an explicit parser map before transferring claims.

## The binary germ and endpoint support ($\Delta_{\mathrm{support}} = 2$)

For an irreflexive relation R, $R(a,b) \implies a \neq b$. Consequently, every admitted primitive cut
has exactly two distinct endpoints: $\Delta_{\mathrm{support}}(a,b) := |\{a,b\}| = 2$.
Witness occurrences, however, may be 1, 2, or more (e.g. `single_oriented_witness_consistent` in `PrimDiff.lean`
constructs an explicit model with 1 forward witness and 0 reverse witnesses).
Pointed universal binary germ $D_2 = (\{0,1\}, 0 \to 1)$ admits a unique edge-preserving map
$f: D_2 \to (A,R)$ with $f(0)=a, f(1)=b$ (`D2_initial_pointed`).
When an observation collapses a pair ($q(a)=q(b)$), supply a tag $t(a)=0, t(b)=1$ to define
$q'(x) = (q(x), t(x))$, resolving the collision while preserving previous readouts.

## Decouple construction stage ($n$) from homotopy depth ($j$)

For a fixed space X, its Postnikov stages $P_j X = \tau_{\le j} X$ preserve homotopy groups through degree j
and remove higher ones. Truncations preserve $\pi_0$, so an empty space followed by a point cannot be successive
truncations of the same space. At fixed stage n, $P_j(\rho(S(n)))$ is the candidate Postnikov tower of realization $\rho$.
Growth across construction stages n remains a separate construction requiring its own maps and preservation proofs.


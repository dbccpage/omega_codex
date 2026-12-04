Start with the named local atlas packet. Read its terms, negative witnesses and missing-evidence warnings. Follow a shared term through one or two dependency edges. For a source dossier such as TFQ-0514, also read its own header and cited proof. State the revision, exact source span, participants, permitted observations or operations, and the question you are trying to answer. Give a worked positive case and the closest case that breaks the proposed inference. Return the proof, replay, counterexample or unresolved term that a second reader can actually inspect. Preserve each participant’s own words if the question concerns an encounter.

## 4. Can a receiving system both read and update the old answer?

> **Packet DER-11, then TFQ-0519.** Give the old language a state `x`, an embedding `u`, and a reader `r` with `r(u(x)) = x`. Add a new state `z` that returns `NON_DESCENT`. Try moving Liv’s filing card into the new representation. Name the old question and proposed target question. Check agreement on the old image, then try a specific withdrawal on both sides of the translation. What happens at `z`? Return a passing old-image example and either a commuting update or two traces where it fails.

A constructive test is to erase the current keep IDs before translating. Reverse the order of two keeps on two sheets, then submit Liv’s withdrawal citing 0. Both people stand and the counters agree before the withdrawal. A reader that sees only those fields cannot implement this update. Try the same comparison with all per-question keep IDs and the next ID. Deriving a decoder for the old image leaves the target’s actual operations to be checked. This is a candidate exercise for the WDP transport lab. [MSS-N worked retraction](../../../../education/003_mssn/reading_guide.md#a-worked-retraction) · [Liv’s two filing orders](../../../../education/000_u0_eschaton/levels/11_which_keep_is_zero.md) · [WDP finite obstruction](../../../../education/8_witnessed_difference_programme/curriculum/710_wdp_finite_obstruction/README.md)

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

### Depth-two term cluster for DER-11

{"root_result_id": "DER-11", "snapshot_revision": "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4", "shared_terms": ["S0_lean_core_host"], "nodes": [{"result_id": "DER-11", "title": "Choice-Free Finite Report Decoding, Image Invariance, and Global-vs-Finite Congruence (OQ-06 / RT-05 / RT-10)", "bucket": "DERIVED", "status_detail": "LEAN4_AND_RUST_VERIFIED", "effective_status": "ESTABLISHED", "holds_on": ["S0_lean_core_host"], "discharged_by": [], "primary_subject_code": "03E", "descriptive_slug": "finite-report-fiber-decoding"}, {"result_id": "DER-05", "title": "Kernel Zero-Equivalence, Residual Quotient Factorization, and Boundary Non-Determination", "bucket": "DERIVED", "status_detail": "LEAN4_AND_RUST_VERIFIED", "effective_status": "ESTABLISHED", "holds_on": ["S0_lean_core_host", "M2_indexed_context_family"], "discharged_by": [], "primary_subject_code": "08A02", "descriptive_slug": "observation-kernel-quotient"}, {"result_id": "OWE-01", "title": "Constructive Type-Theoretic Host Substrate (S0)", "bucket": "OWED", "status_detail": "SUPPLIED_HOST_TERMS", "effective_status": "SUPPLIED_TERMS", "holds_on": ["S0_lean_core_host"], "discharged_by": [], "primary_subject_code": "03B38", "descriptive_slug": "lean-foundation-host"}], "edges": [{"from": "OWE-01", "to": "DER-11", "kind": "supplies_terms", "note": "Node DER-11 requires explicit admission(s) provided by OWE-01."}, {"from": "DER-05", "to": "DER-11", "kind": "derives", "note": "Choice-free report factorization decodeFin refines quotient factorization on Fin n."}, {"from": "OWE-01", "to": "DER-05", "kind": "supplies_terms", "note": "Node DER-05 requires explicit admission(s) provided by OWE-01."}]}

### dag/derivations/05_mssn_sn/tfq_0519_sn_protected_answer_transport.md lines 1–50

# [TFQ-0519] sn-protected-answer-transport

> **Stage**: `MSSN_SN` | **Status**: `OPEN_OBLIGATION`  
> **UUID**: `26db6fbc-6946-5835-975b-48f71515ff5a`  
> **Parent Derivation**: [TFQ-0518](tfq_0518_sn_off_image_refusal_proposal.md)

> The status above is TFQM’s source classification. [Omega migration record](../integration/tfqm/stage_05_records.md)

---

## 1. Abstract & Formal Statement

S(6) recovers the old image exactly, but transporting a protected answer F across the lift u requires a target counterpart F′ with F′∘u = F, and preserving future operations requires the corresponding commuting transition equations. In Lean 4, OldImageLaw u r yields canonical retraction-induced transport retractionTransport r F d satisfying F′∘u = F (retraction_transport_law) and canonical transition lifts (canonical_transition_lift_commutes), including for SnCarrier (snCarrier_answer_transport, snCarrier_canonical_transition_square) and the integer S6Descent slice model (s6Descent_answer_transport, s6Descent_canonical_transition_square), while k-step commuting squares preserve transported answers (commuting_square_preserves_transported_answer). Off the image, F′ has |Q|^(|B|−|A|) counterparts (transport_counterpart_card, transport_off_image_underdetermined), unconstrained target transitions violate preservation (snCarrier_transition_counterexample, s6Descent_transition_counterexample), and the old-image identity alone establishes neither a logical conservative extension off the image (not_conservative_extension_off_image), nor an adjunction (old_image_not_right_inverse, old_image_not_left_galois_adjunction), nor resolution of an unrelated demand (unrelated_demand_not_resolved_by_lift, snCarrier_s6_demand_active).

### Governing Obligation
For each protected answer F supply F′ with F′∘u = F (such as retractionTransport r F d under OldImageLaw u r), and for each future admitted event supply and check the commuting transition square before claiming that the lift preserves that answer or operation.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Further Prerequisites
- [TFQ-0335](tfq_0335_from_typed_old_image_recovery_record_injectivity_of_the_lift_only_and_refuse.md) From typed old-image recovery, record injectivity of the lift only, and refuse

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> The canonical retraction-induced transport, counterpart count, k-step commuting-square preservation, SnCarrier and integer S6Descent instances, and non-implication countermodels are checked in Lean 4; the node remains OPEN because arbitrary future target transitions require case-by-case commuting-square verification, the external Python S6Descent class in 002_oesn/code/sn_core.py is outside this checkout, and the exercise value s₆ = 1 records an issued descent-checking obligation, not a forced survivor.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/ProtectedAnswerTransport.lean::ProtectedAnswerTransport.canonical_transition_lift_commutes`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/ProtectedAnswerTransport.lean#L240)
- [`lean4/ProtectedAnswerTransport.lean::ProtectedAnswerTransport.commuting_square_iff_boolean_answers_preserved_on_image`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/ProtectedAnswerTransport.lean#L250)
- [`lean4/ProtectedAnswerTransport.lean::ProtectedAnswerTransport.commuting_square_preserves_transported_answer`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/ProtectedAnswerTransport.lean#L222)
- [`lean4/ProtectedAnswerTransport.lean::ProtectedAnswerTransport.not_conservative_extension_off_image`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/ProtectedAnswerTransport.lean#L479)
- [`lean4/ProtectedAnswerTransport.lean::ProtectedAnswerTransport.old_image_not_left_galois_adjunction`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/ProtectedAnswerTransport.lean#L514)
- [`lean4/ProtectedAnswerTransport.lean::ProtectedAnswerTransport.retraction_transport_law`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/ProtectedAnswerTransport.lean#L101)
- [`lean4/ProtectedAnswerTransport.lean::ProtectedAnswerTransport.s6Descent_answer_transport`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/ProtectedAnswerTransport.lean#L444)
- [`lean4/ProtectedAnswerTransport.lean::ProtectedAnswerTransport.s6Descent_transition_counterexample`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/ProtectedAnswerTransport.lean#L456)
- [`lean4/ProtectedAnswerTransport.lean::ProtectedAnswerTransport.snCarrier_answer_transport`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/ProtectedAnswerTransport.lean#L342)
- [`lean4/ProtectedAnswerTransport.lean::ProtectedAnswerTransport.snCarrier_canonical_transition_square`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/ProtectedAnswerTransport.lean#L348)
- [`lean4/ProtectedAnswerTransport.lean::ProtectedAnswerTransport.snCarrier_transition_counterexample`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/ProtectedAnswerTransport.lean#L400)
- [`lean4/ProtectedAnswerTransport.lean::ProtectedAnswerTransport.transport_counterpart_card`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/ProtectedAnswerTransport.lean#L163)
- [`lean4/ProtectedAnswerTransport.lean::ProtectedAnswerTransport.transport_off_image_underdetermined`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/ProtectedAnswerTransport.lean#L138)

### education/003_mssn/reading_guide.md lines 1–43

# Reading the MSS verification atlas

AuthorityEffect: None. The MSS atlas has entries 0–100. An entry is a
specification with a carrier, grammar, evaluator and lift obligations; its
presence does not certify that Genesis derived that stage.

Read [the foundational monograph](../../atlas/archive/000_genesis/paper/paper.md) alongside the
[levels index](levels/README.md). Start with [extension and retraction](levels/level_06_tower_extension_retraction.md)
before using higher entries. The former frontier laboratories (retired 2026-10-06)
explored particular finite examples; a hardcoded status or count in a notebook
does not verify the corresponding implementation.

## Separate the questions at each entry

| Question | Evidence needed |
| --- | --- |
| Is the word syntactically admitted? | The declared grammar and parser result |
| Does the evaluator compute the claimed value? | Actual inputs, implementation and independent replay |
| Is this a lawful lift? | Obstruction, preservation, non-destruction, budget/permission and terminal route |
| Is it a native Genesis stage? | Source provenance for that derivation |
| May it execute an effect? | Recognized permission under the active policy |

The [Genesis guide](../004_u1_genesis/primitives/reading_guide.md) explains the source
regimes; the [S(n) guide](../002_sn/reading_guide.md) explains its seven-stage
native core. Matching index numbers between these estates establish none
of the five claims in the table.

## A worked retraction

Suppose the old language contains x, the new language contains u(x) and z,
and r(u(x))=x while r(z)=`NON_DESCENT`. This satisfies the old-image law.
It does not establish an inverse on z, or permission to add z. The
[WDP transport lab](../8_witnessed_difference_programme/curriculum/710_wdp_finite_obstruction/concepts/lesson_710_04_admission_and_transport.md)
contrasts this partial syntax contract with a supplied linear projection.
Checked cochain maps require commuting differential squares; equal matrix
dimensions alone do not identify their intermediate carriers.

For N≥22, `128+8(N-22)` is internal evaluator-dispatch metadata. For N=23
it equals 136. This integer is not an MSS wire opcode. The wire remains the
declared boundary-expression language.

## Verify the normalization of a proposed quantum lift


### fm/lean/U0/DecisionMemory.lean lines 1–123

import KeepEndorsement
import EmbeddedLimits
import LGGR.LggrVIII

namespace U0.DecisionMemory

open KeepEndorsement

structure Event where
  day : Nat
  question : Question
  statement : Statement

/-- A rejected filing leaves the sheet available for the next event. -/
def advance (h : History) (e : Event) : History :=
  (file h e.day e.question e.statement).getD h

def keepId : Option Entry → Option Nat
  | some ⟨id, _, _, .keep⟩ => some id
  | _ => none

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

private theorem filed_agreed : Filed agreed :=
  Filed.step (day := 1) (q := tom) (s := .keep)
    (Filed.step (day := 1) (q := liv) (s := .keep) Filed.empty rfl) rfl

theorem joint_loses_next_decision :
    ∃ a b : History, Filed a ∧ Filed b ∧ joint 7 .privateReview a = joint 7 .privateReview b ∧
      joint 7 .privateReview (advance a ⟨3, liv, .keep⟩) = true ∧
      joint 7 .privateReview (advance b ⟨3, liv, .keep⟩) = false := by
  have h : Filed one := Filed.step (day := 2) (q := liv) (s := .withdraw 0) filed_agreed rfl
  exact ⟨one, two, h, Filed.step (day := 2) (q := tom) (s := .withdraw 1) h rfl, rfl, rfl, rfl⟩

/-- Even both stance bits and the next ID collide when the two keeps were
filed in opposite orders. Only the first sheet accepts Liv's citation of 0. -/
theorem stance_bits_lose_citation :
    ∃ a b : History, Filed a ∧ Filed b ∧ a.length = b.length ∧
      stands liv a = stands liv b ∧ stands tom a = stands tom b ∧
      allowed liv (.withdraw 0) a = true ∧ allowed liv (.withdraw 0) b = false := by
  let reversed : History := [⟨1, 1, liv, .keep⟩, ⟨0, 1, tom, .keep⟩]
  have h : Filed reversed := Filed.step (day := 1) (q := liv) (s := .keep)
    (Filed.step (day := 1) (q := tom) (s := .keep) Filed.empty rfl) rfl
  exact ⟨agreed, reversed, filed_agreed, h, rfl, rfl, rfl, rfl, rfl⟩

/-- Two requests charged to one signed-delta budget must also pass the joint test. -/
def within (limit delta : Int) : Bool := decide (LggrVIII.absInt delta ≤ limit)

theorem independent_budget_checks_insufficient :
    ¬ ∀ limit x y : Int, limit > 0 → (within limit x && within limit y) = true →
      within limit (x + y) = true := by
  obtain ⟨x, y, limit, pos, hx, hy, over⟩ := LggrVIII.cross_branch_audit_splice_budget_breach
  intro combine
  have localPass : (within limit x && within limit y) = true := by simp [within, hx, hy]
  have fits := of_decide_eq_true (combine limit x y pos localPass)
  exact (Int.not_le_of_gt over) fits

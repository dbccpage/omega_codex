Start with the named local atlas packet. Read its terms, negative witnesses and missing-evidence warnings. Follow a shared term through one or two dependency edges. For a source dossier such as TFQ-0514, also read its own header and cited proof. State the revision, exact source span, participants, permitted observations or operations, and the question you are trying to answer. Give a worked positive case and the closest case that breaks the proposed inference. Return the proof, replay, counterexample or unresolved term that a second reader can actually inspect. Preserve each participant’s own words if the question concerns an encounter.

## 7. Can a reader reproduce the MUB verdict and its justification?

> **Packet DER-11, then TFQ-0519.** In seed 2312 ask two readers separate questions. The first must return the recorded leaf verdict from the four-bit address. The second must identify a classified pattern and the cell and branch evidence needed to check it. Enumerate the 16 coordinate projections for the first task. For the second, compare leaves `0010` and `0011`, then change an enclosure while preserving the address. Return the successful projections, one pair defeating the others, and the first missing piece of evidence for the second reader.

The third address bit suffices for the recorded binary verdict on these 16 leaves. Dropping it identifies `0000` and `0010`, whose verdicts differ. Keeping it still groups `0010` and `0011`, which have four and one classified patterns. Say exactly which fact any proposed lift preserves on this seed. Generalizing to another ball or to all admissible reference pairs introduces new coverage obligations. [Witness-tower comparison](sn_mssn_witness_tower.md#where-the-witness-travels) · [Seed archive](../../../../experiments/product_paper_ripper/mub6_classification/evidence/b2312/tree.json) · [Geometry replay receipt](../../../../experiments/product_paper_ripper/mub6_classification/evidence/b2312-replay.json)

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

### atlas/archive/000_genesis/docs/sn_mssn_witness_tower.md lines 45–59


## Where the witness travels

**Dirichlet characters.** Reduce the units modulo 12 to their residues modulo 4. This merges 1 with 5 and 7 with 11. For an arbitrary sign table, agreement at 1 and 5 leaves the other pair open. For a sign character $\chi$, multiplication supplies $\chi(5x)=\chi(5)\chi(x)$. Since multiplying by 5 exchanges both pairs, **the one value $\chi(5)$ decides whether the entire character factors through the smaller modulus**. The table $(+,+,+,-)$ in the order $1,5,7,11$ shows exactly which inference fails without multiplicativity. In the mirror example the same movement can occur twice while another person imitates it. A rule transporting identity would need its own evidence. More generally a rule $P\to Q$ carries a positive witness forward and a refutation backward. [Lean character and transport theorems](../../../../education/002_sn/lean4/MirrorWitnessTransport.lean) · [Source-bound verification](../../../../education/002_sn/docs/mirror_witnesses_20261204/verification.json)

**An actual step in the compact Dirichlet GRH argument.** At a point $\rho$ in the relevant region, the residue numerator sums the orders of zeros for a family of characters minus those of their quadratic twists. Signed differences can cancel. The upstream argument chooses one twist that is zero-free there for every character in the family. What remains is a sum of nonnegative orders. It is positive exactly when some character has a zero at $\rho$. The scalar thus preserves the answer to an existence question even though the character’s identity is lost. Producing the twist, controlling the region, and obtaining the analytic bound are independent mathematical achievements. A shorter proof via the tower would need to discharge one of those obligations and demonstrate the saving. [Residue formula](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean) · [Simultaneous twist](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean) · [Omega’s quantitative tests and counterexamples](../../../../experiments/riemann_hypo/docs/grh-projection/README.md)

**MUB(6), reading a verdict.** For seed 2312 the archive contains 16 four-bit leaf addresses and 215 pattern decisions. Call a leaf classified when it has at least one classified pattern. In all eight leaves with third bit 0 there are 28 excluded and zero classified patterns in total. In the other eight there are 164 excluded and 23 classified. Among the 16 ways of retaining a subset of address coordinates, precisely the eight retaining the third bit recover this verdict. Addresses 0000 and 0010 agree on every other bit and have opposite verdicts. But 0010 and 0011 both read “classified” while they contain four and one classified patterns, respectively. The original geometry replay needed the cell enclosure. Halving a radius in 0000 left its address intact and the coverage check failed. [Seed tree](../../../../experiments/product_paper_ripper/mub6_classification/evidence/b2312/tree.json) · [Pattern archive](../../../../experiments/product_paper_ripper/mub6_classification/evidence/b2312/leaves.tar) · [Original and altered-radius receipts](../../../../experiments/product_paper_ripper/mub6_classification/evidence/b2312-replay.json)

**MUB(6), carrying the proof.** At the standard coordinate/Fourier pair there are 16 completing bases in Grassl’s classification. Carroll exhibits eight rays meeting all 16. Eight disjoint completions require at least eight rays in any such hitting set. Squared overlap between any two selected rays stays away from $1/6$, so two completing bases cannot themselves be mutually unbiased. This is an exact minimum witness for a geometric task. A separate phase-box argument covers five named seed balls on their supplied ray enclosures, and two products of regions suffice on each of two specified Fourier–Diţă tiles. A global version of Carroll’s construction needs coverage wherever the local argument is to be used. The Cárdenes Wuttig–Tindall global argument has its own coverage proof. [Exact eight-ray construction and lower bound](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/kits/fourier-eight-rays/README.md) · [Five balls and two tiles](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscript/forced-rays/local-replacement/README.md) · [Global coverage argument](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/PROOF.md)

For the five seed balls, the hitting box itself gives a stronger numerical conclusion. Its half-widths are $h=(15,16,29,13,11)$ in units of $2\pi/192$. Two rays in the box differ in coordinate $j$ by at most $\pi h_j/48$. The real part of six times their dephased inner product is at least $1+\sum_j\cos(\pi h_j/48)>3$, so their squared overlap exceeds $1/4$. For an exact lower bound use $t_j=22h_j/(7\cdot48)<2$ and $\cos(t_j)\ge 1-t_j^2/2+t_j^4/24-t_j^6/720$. The rational sum already exceeds three. This deduction uses the *inner* box and inherits the five-ball enclosure terms. [Box definition and hitting theorem](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscript/forced-rays/local-replacement/paper.tex) · [Rational replay](../code/tests/test_witness_tower.py)

The same test works across an operation. To predict tomorrow’s report from today’s, take the protected question to be $f(x)=q(Tx)$. For a linear operator $T$ and a quotient by a subspace $M$, this is possible exactly when $T(M)\subseteq M$. Otherwise $0$ and an $x\in M$ with $Tx\notin M$ have the same report now and different ones next. An agent reporting a verdict and an agent independently checking it likewise have different tasks. Transporting the second task requires the inputs and authority used in the check. [Protected operations](../../../../dag/derivations/05_mssn_sn/tfq_0519_sn_protected_answer_transport.md) · [Woland’s paired reuse tests](https://github.com/dbccpage/anomalon/blob/529b65570b4e0abfe711b797867f7d2ee89e06cc/omega_engine_woland/tests/test_checked_ddc_reuse.py#L174-L194)


### atlas/archive/000_genesis/code/tests/test_witness_tower.py lines 1–156

"""Finite witnesses for the glyph, repair and address counts in the Genesis Atlas."""

from collections import Counter
from fractions import Fraction
import gzip
from itertools import product
import json
from pathlib import Path
import sys
import tarfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from replay import GENESIS, PRE, REPO

sys.path.insert(0, str(GENESIS / "code"))
sys.path.insert(0, str(PRE / "code/grammar"))
from check_grammars import Grammar
from derivation.candidates import Bounds
from derivation.engine import READINGS, challenge3_report
from derivation.model import AdmitForm, AdmitInst, Impose, replay
from derivation.observe import collapsed_pairs, derivable, plug, profiles, satisfies


class WitnessTowerExamples(unittest.TestCase):
    def test_original_spellings_and_three_outcome_task(self):
        sn = Grammar((REPO / "education/002_sn/grammar/sn.ebnf").read_text(encoding="utf-8"))
        mss = Grammar((REPO / "education/003_mssn/grammar/mssn.ebnf").read_text(encoding="utf-8"))
        self.assertTrue(sn.accepts("ground_token", "<>"))
        self.assertTrue(mss.accepts("raw_glyphs", "<>"))
        self.assertFalse(mss.accepts("word", "<>"))
        self.assertTrue(sn.accepts("retained_pair", "<ab>"))
        self.assertFalse(sn.accepts("sn_presentation", "a"))
        sample = "a0>b2>c1>a0"
        self.assertFalse(mss.accepts("glyph_path", sample))
        self.assertTrue(mss.accepts("label_path", sample))
        self.assertTrue(mss.accepts("suffix_path", sample))

        # The first outcome keeps 'a'. Try all single-glyph codes for the others.
        for alphabet in ("a", "ab", "abc"):
            feasible = any(len({"a", second, third}) == 3
                           for second, third in product(alphabet, repeat=2))
            self.assertEqual(feasible, len(alphabet) >= 3)
        words = ("a", "aa", "aaa")
        self.assertTrue(all(mss.accepts("word", word) for word in words))
        self.assertEqual(set("".join(words)), {"a"})
        self.assertEqual(tuple(map(len, words)), (1, 2, 3))

    def test_minimum_tag_alphabet_for_one_question(self):
        # Ask a three-valued question of three histories with a two-valued report.
        for reports in product(range(2), repeat=3):
            for answers in product(range(3), repeat=3):
                fibers = [{a for r, a in zip(reports, answers) if r == value} for value in reports]
                width = max(map(len, fibers))
                for alphabet in range(1, 4):
                    feasible = False
                    for tags in product(range(alphabet), repeat=3):
                        inputs = list(zip(reports, tags))
                        decoder = dict(zip(inputs, answers))
                        if tuple(decoder[key] for key in inputs) == answers:
                            feasible = True
                            break
                    self.assertEqual(feasible, alphabet >= width)

    def test_two_item_repairs_by_arity_and_endpoint_exchange(self):
        for reading in READINGS:
            base = replay(reading.genesis)
            a, b = reading.target
            exchange = dict(enumerate(range(base.n_data())))
            exchange[a], exchange[b] = b, a
            class_counts = []
            for arity in range(1, 9):
                representatives = set()
                for args in product(range(base.n_data()), repeat=arity):
                    swapped = tuple(exchange[d] for d in args)
                    if swapped != args:
                        representatives.add(min(args, swapped))
                expected = 2 ** (arity - 1) if reading.name == "L" else (3 ** arity - 1) // 2
                self.assertEqual(len(representatives), expected)
                class_counts.append(len(representatives))
            # Compare the two lowest arities with the original semantic enumerator.
            original = challenge3_report(reading, Bounds(max_items=2, max_arity=2))["mu1"]
            self.assertEqual(len(original["iso_classes"]), sum(class_counts[:2]))

            symmetric = replay(
                (Impose(a, b), AdmitForm(2), AdmitInst(0, (a, b)), AdmitInst(0, (b, a))),
                base,
            )
            swapped_facts = {(form, tuple(exchange[d] for d in args))
                             for form, args in symmetric.insts}
            self.assertEqual(swapped_facts, symmetric.insts)
            context = (0, (None, a))
            self.assertFalse(derivable(symmetric, plug(context, a)))
            self.assertTrue(derivable(symmetric, plug(context, b)))

    def test_fresh_unary_rounds_from_each_repaired_reading(self):
        for reading in READINGS:
            a, b = reading.target
            state = replay((*reading.genesis, Impose(a, b), AdmitForm(1), AdmitInst(0, (a,))))
            initial_classes = len(set(profiles(state)))
            rounds = 0
            while pairs := collapsed_pairs(state):
                target = pairs[0]
                before = len(set(profiles(state)))
                fresh = len(state.forms)
                state = replay((Impose(*target), AdmitForm(1), AdmitInst(fresh, (target[0],))), state)
                self.assertTrue(satisfies(state))
                self.assertEqual(len(set(profiles(state))), before + 1)
                rounds += 1
            self.assertEqual(rounds, state.n_data() - initial_classes)
            self.assertEqual(rounds, 0 if reading.name == "L" else 1)

    def test_seed_2312_coordinate_projections(self):
        seed = REPO / "experiments/product_paper_ripper/mub6_classification/evidence/b2312"
        tree = json.loads((seed / "tree.json").read_bytes())
        counts = {}
        with tarfile.open(seed / "leaves.tar") as archive:
            for child in tree["tree"]["children"]:
                name = child["normal_form"]
                with archive.extractfile(f"leaves/{name}.json.gz") as leaf:
                    data = json.loads(gzip.decompress(leaf.read()))
                address = tuple(data["cell"])
                self.assertEqual(name, "_".join(map(str, (1, *address))))
                self.assertEqual(data["ball"], 2312)
                self.assertNotIn(address, counts)
                normal = data["normal_form"]
                decisions = Counter(p["status"] for p in normal["patterns"].values())
                self.assertEqual(decisions.total(), normal["pattern_count"])
                self.assertLessEqual(set(decisions), {"CLASSIFIED", "EXCLUDED"})
                counts[address] = decisions
        self.assertEqual(set(counts), set(product(range(2), repeat=4)))
        verdicts = {address: row["CLASSIFIED"] > 0 for address, row in counts.items()}
        for bit, totals in enumerate(((28, 0), (164, 23))):
            matching = [row for addr, row in counts.items() if addr[2] == bit]
            actual = tuple(sum(r[key] for r in matching) for key in ("EXCLUDED", "CLASSIFIED"))
            self.assertEqual(actual, totals)
        for mask in product((False, True), repeat=4):
            possible = {}
            for address, verdict in verdicts.items():
                kept = tuple(d for d, retain in zip(address, mask) if retain)
                possible.setdefault(kept, set()).add(verdict)
            self.assertEqual(all(len(values) == 1 for values in possible.values()), mask[2])
        self.assertNotEqual(verdicts[0, 0, 0, 0], verdicts[0, 0, 1, 0])
        self.assertEqual(counts[0, 0, 1, 0]["CLASSIFIED"], 4)
        self.assertEqual(counts[0, 0, 1, 1]["CLASSIFIED"], 1)

    def test_squared_overlap_for_the_inner_phase_box(self):
        # For 0 <= t <= 2, cos(t) >= 1 - t²/2 + t⁴/24 - t⁶/720.
        # Each coordinate difference is <= pi*h/48 < (22/7)*h/48 < 2.
        lower_sum = Fraction(1)
        for h in (15, 16, 29, 13, 11):
            t = Fraction(22 * h, 7 * 48)
            self.assertLess(t, 2)
            lower_sum += 1 - t**2 / 2 + t**4 / 24 - t**6 / 720
        self.assertGreater(lower_sum, 3)
        self.assertGreater((lower_sum / 6) ** 2, Fraction(1, 4))

### dag/derivations/05_mssn_sn/tfq_0519_sn_protected_answer_transport.md lines 1–40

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

### Leaf decisions selected from b2312/leaves.tar (SHA-256 ad8ec568ed2b72dc2fd96878b770d9685d6dba8948902fc0c27a2a5697fec48a)

[{"file": "leaves/1_0_1_0_1.json.gz", "address": [0, 1, 0, 1], "record_sha256": "6fb50521a0607b3c602319f698657445a88874278a5cf2520977f78f82dc2bef", "radius": "0x1.47ae147ae148cp-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "EXCLUDED", "1": "EXCLUDED", "2": "EXCLUDED"}}, {"file": "leaves/1_0_1_0_0.json.gz", "address": [0, 1, 0, 0], "record_sha256": "4df02e119244907fd3039a25af4609ae9b0d9a05ffc4825fcb286b31bc1f5e3b", "radius": "0x1.47ae147ae148ep-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "EXCLUDED", "1": "EXCLUDED", "2": "EXCLUDED"}}, {"file": "leaves/1_0_0_0_1.json.gz", "address": [0, 0, 0, 1], "record_sha256": "047248a1126f27e614ad443929b1244c0a796558a844ae5d79815be5b6f445f9", "radius": "0x1.47ae147ae1495p-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "EXCLUDED"}}, {"file": "leaves/1_0_0_0_0.json.gz", "address": [0, 0, 0, 0], "record_sha256": "c0b8b4641170de5e7688c8576ac5fac066fedb4fdeec797b8be4f995799585e9", "radius": "0x1.47ae147ae148cp-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "EXCLUDED"}}, {"file": "leaves/1_1_1_0_1.json.gz", "address": [1, 1, 0, 1], "record_sha256": "4609f6b29b550e36931996b1008fbd0e09ded5a8ec95d35c8972816c2913e495", "radius": "0x1.47ae147ae148cp-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "EXCLUDED", "1": "EXCLUDED", "2": "EXCLUDED", "3": "EXCLUDED"}}, {"file": "leaves/1_1_1_0_0.json.gz", "address": [1, 1, 0, 0], "record_sha256": "6db6496d262975d3ea2f92f7d5f7cf600f20aa4dafaed490f0b3d91343e7564d", "radius": "0x1.47ae147ae148bp-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "EXCLUDED", "1": "EXCLUDED", "2": "EXCLUDED"}}, {"file": "leaves/1_1_0_0_0.json.gz", "address": [1, 0, 0, 0], "record_sha256": "7876feb035b3e8da1798eefb6b5fc4850b1b9e46be7f919d0f8095044427a897", "radius": "0x1.47ae147ae1490p-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "EXCLUDED", "1": "EXCLUDED", "2": "EXCLUDED"}}, {"file": "leaves/1_1_0_0_1.json.gz", "address": [1, 0, 0, 1], "record_sha256": "f2b2036776cedac0c03ff5013e2d055f434bf1e6c9d6969dc0515c7001d041d6", "radius": "0x1.47ae147ae1483p-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "EXCLUDED", "1": "EXCLUDED", "2": "EXCLUDED", "3": "EXCLUDED", "4": "EXCLUDED", "5": "EXCLUDED", "6": "EXCLUDED", "7": "EXCLUDED", "8": "EXCLUDED", "9": "EXCLUDED"}}, {"file": "leaves/1_0_0_1_1.json.gz", "address": [0, 0, 1, 1], "record_sha256": "ff2b6eea1483c807a199e5289426349361c6c1490b90f7815720eb7e152f02d4", "radius": "0x1.47ae147ae148bp-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "EXCLUDED", "1": "EXCLUDED", "2": "EXCLUDED", "3": "EXCLUDED", "4": "EXCLUDED", "5": "EXCLUDED", "6": "EXCLUDED", "7": "EXCLUDED", "8": "EXCLUDED", "9": "EXCLUDED", "10": "EXCLUDED", "11": "EXCLUDED", "12": "EXCLUDED", "13": "EXCLUDED", "14": "EXCLUDED", "15": "EXCLUDED", "16": "EXCLUDED", "17": "CLASSIFIED", "18": "EXCLUDED", "19": "EXCLUDED", "20": "EXCLUDED", "21": "EXCLUDED", "22": "EXCLUDED", "23": "EXCLUDED"}}, {"file": "leaves/1_1_0_1_0.json.gz", "address": [1, 0, 1, 0], "record_sha256": "4f2a7ff56600fff99b1bc49f5165cf16cf5f1124da35557eddfea959ca3b5e01", "radius": "0x1.47ae147ae148cp-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "EXCLUDED", "1": "EXCLUDED", "2": "EXCLUDED", "3": "EXCLUDED", "4": "EXCLUDED", "5": "CLASSIFIED", "6": "EXCLUDED", "7": "CLASSIFIED", "8": "EXCLUDED", "9": "EXCLUDED", "10": "EXCLUDED", "11": "EXCLUDED"}}, {"file": "leaves/1_0_1_1_1.json.gz", "address": [0, 1, 1, 1], "record_sha256": "e51b45dfdb61eef698b1d0c2b5339024de6654fe7dddadca565a87cabe6d1ff8", "radius": "0x1.47ae147ae1490p-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "CLASSIFIED", "1": "EXCLUDED", "2": "CLASSIFIED", "3": "EXCLUDED", "4": "EXCLUDED", "5": "EXCLUDED", "6": "EXCLUDED", "7": "EXCLUDED", "8": "EXCLUDED", "9": "EXCLUDED", "10": "EXCLUDED", "11": "EXCLUDED", "12": "CLASSIFIED", "13": "EXCLUDED", "14": "CLASSIFIED", "15": "EXCLUDED", "16": "EXCLUDED", "17": "EXCLUDED", "18": "EXCLUDED", "19": "EXCLUDED", "20": "EXCLUDED", "21": "EXCLUDED", "22": "EXCLUDED", "23": "EXCLUDED"}}, {"file": "leaves/1_1_1_1_0.json.gz", "address": [1, 1, 1, 0], "record_sha256": "ee21aeb6f6feaea949a737ecade0bde9fe87ff2fd4c3bf422f0eafded630a424", "radius": "0x1.47ae147ae1495p-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "EXCLUDED", "1": "EXCLUDED", "2": "EXCLUDED", "3": "EXCLUDED", "4": "EXCLUDED", "5": "EXCLUDED", "6": "EXCLUDED", "7": "EXCLUDED", "8": "EXCLUDED", "9": "EXCLUDED", "10": "CLASSIFIED", "11": "CLASSIFIED", "12": "EXCLUDED", "13": "EXCLUDED", "14": "EXCLUDED", "15": "EXCLUDED", "16": "EXCLUDED", "17": "EXCLUDED", "18": "EXCLUDED", "19": "EXCLUDED", "20": "EXCLUDED", "21": "EXCLUDED", "22": "EXCLUDED", "23": "EXCLUDED", "24": "EXCLUDED"}}, {"file": "leaves/1_1_1_1_1.json.gz", "address": [1, 1, 1, 1], "record_sha256": "18f862c84e815b2975d754ddd6520fc2dc16af12b12a5d67a5952c94f23b6b04", "radius": "0x1.47ae147ae148cp-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "EXCLUDED", "1": "EXCLUDED", "2": "EXCLUDED", "3": "EXCLUDED", "4": "EXCLUDED", "5": "EXCLUDED", "6": "EXCLUDED", "7": "EXCLUDED", "8": "EXCLUDED", "9": "EXCLUDED", "10": "CLASSIFIED", "11": "EXCLUDED", "12": "CLASSIFIED", "13": "EXCLUDED", "14": "EXCLUDED", "15": "EXCLUDED", "16": "EXCLUDED", "17": "EXCLUDED", "18": "EXCLUDED", "19": "EXCLUDED", "20": "EXCLUDED", "21": "EXCLUDED", "22": "EXCLUDED", "23": "EXCLUDED", "24": "EXCLUDED", "25": "EXCLUDED", "26": "EXCLUDED", "27": "EXCLUDED", "28": "EXCLUDED", "29": "EXCLUDED"}}, {"file": "leaves/1_0_1_1_0.json.gz", "address": [0, 1, 1, 0], "record_sha256": "76ae66bc45716a1460ce95c42a7c178d474e9f15ec6a11c34b2e9e86278c8353", "radius": "0x1.47ae147ae1483p-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "CLASSIFIED", "1": "CLASSIFIED", "2": "EXCLUDED", "3": "EXCLUDED", "4": "EXCLUDED", "5": "EXCLUDED", "6": "EXCLUDED", "7": "EXCLUDED", "8": "EXCLUDED", "9": "EXCLUDED", "10": "CLASSIFIED", "11": "CLASSIFIED", "12": "EXCLUDED", "13": "EXCLUDED", "14": "EXCLUDED", "15": "EXCLUDED", "16": "EXCLUDED", "17": "EXCLUDED", "18": "EXCLUDED", "19": "EXCLUDED"}}, {"file": "leaves/1_1_0_1_1.json.gz", "address": [1, 0, 1, 1], "record_sha256": "ab197b1cf9baf13bc0438a9f8a76ae779b99c03bbfbd88f8ec9eccd6990267c8", "radius": "0x1.47ae147ae148ep-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "EXCLUDED", "1": "EXCLUDED", "2": "EXCLUDED", "3": "EXCLUDED", "4": "EXCLUDED", "5": "EXCLUDED", "6": "EXCLUDED", "7": "EXCLUDED", "8": "EXCLUDED", "9": "EXCLUDED", "10": "EXCLUDED", "11": "EXCLUDED", "12": "EXCLUDED", "13": "EXCLUDED", "14": "EXCLUDED", "15": "EXCLUDED", "16": "EXCLUDED", "17": "EXCLUDED", "18": "EXCLUDED", "19": "EXCLUDED", "20": "EXCLUDED", "21": "EXCLUDED", "22": "EXCLUDED", "23": "EXCLUDED", "24": "EXCLUDED", "25": "EXCLUDED", "26": "EXCLUDED", "27": "EXCLUDED", "28": "CLASSIFIED", "29": "CLASSIFIED", "30": "CLASSIFIED", "31": "CLASSIFIED", "32": "EXCLUDED", "33": "EXCLUDED", "34": "EXCLUDED", "35": "EXCLUDED"}}, {"file": "leaves/1_0_0_1_0.json.gz", "address": [0, 0, 1, 0], "record_sha256": "8679a44aba811c5b6706f22bba76be7373e9539581068f537f24840ba565548a", "radius": "0x1.47ae147ae148cp-4", "label_radius": "0x1.eb851eb851eb8p-6", "pattern_status": {"0": "EXCLUDED", "1": "EXCLUDED", "2": "EXCLUDED", "3": "EXCLUDED", "4": "EXCLUDED", "5": "EXCLUDED", "6": "EXCLUDED", "7": "EXCLUDED", "8": "EXCLUDED", "9": "CLASSIFIED", "10": "EXCLUDED", "11": "CLASSIFIED", "12": "EXCLUDED", "13": "CLASSIFIED", "14": "EXCLUDED", "15": "CLASSIFIED"}}]

### Geometry and cell enclosure

# Closed-cell containment for seed 2312

The level-zero chart is the radius-`r` ball in four real coordinates. Its enclosing cube is `r[-1,1]^4`. The deposited tree splits that cube once. Each of the sixteen bit vectors chooses a closed half-interval on each axis. The verifier checks the addresses and both endpoints, so adjacent children meet on the same face. This establishes coverage of the chart ball on the terms of its parametrization.

The seed index supplies the tree digest and scope. The actual center, radius, frame, orientation and box count come from element 2312 of the original seed atlas. The five fields in [seed-chart.json](seed-chart.json) reproduce that element's `theta0`, `Mth`, `r`, `o` and `k`. The upstream compressed atlas has SHA-256 `33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf`. The tree and leaf tar together have the indexed certificate digest `51469cd5125493d5af8f73ff0205b4acf455ee1d1e471fdc056941a20bdcadbc`. The deposited data carry the authors' notice. [Pinned atlas](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/proof/seed_atlas/results/seed_atlas_certificate.json.gz) · [Seed index](../balls.tsv) · [Upstream license](LICENSE)

For each child let `u` be the center of its normalized cube, `M` the seed frame, and `t` and `s` the seed and leaf centers. Both implementations read the printed hexadecimal coordinates as exact dyadic rationals. They check that the leaf uses the same frame, orientation and box count and evaluate

```text
M d = t - s + r M u
h = leaf_radius - r
h > 0  and  h² > d·d .
```

Here `r` is also the child's circumradius because each of its four half-edges has length `r/2`. The strict inequality therefore encloses the entire closed cell. For this seed all 16 comparisons succeed on the supplied representatives with zero phase wraps. Python solves the linear equations directly. Rust compares integer-rational determinants using Cramer's rule. They share a reader that authenticates and unpacks the deposited archive.

From the repository root run

```sh
python3 -B atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code/python/check_parity.py --ct-seed-geometry
```

Both verifiers require a positive seed radius and exactly four center coordinates in every chart. They rejected zero and negative seed radii and a fifth coordinate added to either center. Both checked all 16 cells of the deposited seed. On the first cell they rejected a leaf radius reduced to the seed radius and a face moved inward by exactly `1/10^12` in chart coordinates. These controls mutate the mathematical inputs after the archive checks. The matching refusal codes were `cell_not_contained` and `incomplete_split`.

Independent classification still requires the Stage C preconditions, construction of the complete column-pattern cover, and the inequalities for each excluded or classified pattern. The geometry receipt reports zero normal-form leaves replayed. The separate upstream replay records eight empty and eight classified leaves. [Upstream replay receipt](../b2312-replay.json)

## The two side systems at each center

The deposited horizontal phase matrix gives a dephased phase at entry `(i,j)` by subtracting entries `(i,0)` and `(0,j)` and adding `(0,0)`. Read the six side phases in rows 1–2 and columns 3–5. Transpose for the column system. Write the two complete phase rows as `u,v`. Their first three entries are fixed by the four seed phases, including the leading zero. The other six entries are variables. The map `F` consists of the real and imaginary parts of the following three sums.

```text
sum_j exp(i u_j)       sum_j exp(i v_j)       sum_j exp(i (u_j-v_j))
```

Each component of a sampled exponential has error below `e = 2^-72`. Both implementations evaluate the degree-80 Taylor polynomial by Horner's rule on a grid of spacing `2^-90`, refusing arguments of magnitude above 8. Rounding at each step propagates additively to at most `exp(8) 2^-90` per component. The integral Taylor remainder is bounded by `8^81/81!`. Their sum is smaller than `e`.

Let `Y` be the exact rational inverse of the sampled Jacobian at the proposed six phases, and `h = 2^-32`. Over the closed cube of radius `h`, each entry of the true Jacobian differs from the sampled entry by at most `2h + e`. Each phase difference moves by at most `2h`, and the derivatives of sine and cosine have absolute value at most one. If `f` is the infinity norm of the sampled residual, the check evaluates

```text
||Y||∞ ( f + 6e + 6(2h+e)h ) < h .
```

This gives both strict self-mapping and a contraction for `x ↦ x − Y F(x)` on that cube. Each successful comparison certifies a unique zero there. For the resulting side matrix `S` with first row all ones, the verifier also checks the sign of the imaginary part of `perm(S) det(S)^2 conjugate(product(S))` against the deposited orientation, reversing the sign for the transposed system. Expanded out, this expression has 216 unit-product terms with 12 phase factors apiece. Each sampled factor differs from its value at the root by at most `h + 2e`. Telescoping the products and using `(1+2e)^11 < 2` gives total error below `216 × 24 × (h+2e)`. [Pinned upstream center equations and signature](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/proof/seed_atlas/cert/wholeball.py#L135-L181)

All 32 local side systems passed in both languages. Replacing a deposited side phase and reversing the declared orientation each produced `center_side_not_certified` on the first cell. These center checks leave the full-cell continuation and the normal-form pattern inequalities open.

## Unitary completion at the centers

On the two certified side cubes, let E be the upper-left seed block, B the upper-right side and C the lower-left side. All their entries have modulus one. The two systems of Gram equations give EE* + BB* = 6I and E*E + C*C = 6I. The completion formula in the source is D = −CE*(B*)⁻¹. [Upstream formula](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/proof/seed_atlas/cert/patches.py#L24-L43)

Both implementations use the rational Taylor samples above. Each differs from its unit-modulus entry by at most δ = 2⁻³² + 2·2⁻⁷² in the complex plane. Each product of two samples differs from the exact product by at most 2δ + δ² < 3δ. The first row of B consists of ones, so its determinant has six two-factor terms. Subtracting 18δ from the larger absolute component of the sampled determinant gives a positive lower bound s for |det B|. Each cofactor has absolute value at most two, hence every column sum of |(B*)⁻¹| is at most 6/s.

Let D₀ consist of the nine unit-modulus entries proposed in the dephased record. The cross-row residual R = CE* + D₀B* has six terms per entry. For each sampled entry the verifier checks

```text
6 (|Re R_sample| + |Im R_sample| + 18δ) < 2⁻²² s .
```

Since D₀ − D = R(B*)⁻¹, every entry of D is within 2⁻²² of its proposed value. The completed matrix divided by √6 is unitary. Indeed BB* = 6I − EE* is positive definite, and E*E and EE* have the same eigenvalues. Thus C*C = 6I − E*E is invertible. The identity I + E*(6I − EE*)⁻¹E = 6(6I − E*E)⁻¹ gives CC* + DD* = 6I, and the defining equation for D makes the cross block zero.

The 16 checks cover 144 proposed entries. Replacing the first child's (3,3) phase by its (3,4) phase, with zero-based indices, preserves both oriented side checks and produces `center_completion_not_certified`. Exact unimodularity of the nine inferred entries, continuation across each cell, and the normal-form verdicts are separate obligations.

## Continuation of the side roots across each child ball

The four-parameter ball has coordinates `w`, with Euclidean norm at most the deposited child radius. For the two horizontal side rows, use the recorded seed frame for the four corner phases and the dephased `U` matrix for the six unknown phases. This gives an affine prediction at each `w`. The vertical calculation transposes the phase and tangent matrices. The unknown correction `x` ranges over a closed six-dimensional cube of maximum norm `ρ = 1/64`.

Each of the three complex Gram equations is a sum of six terms of the form `exp(i(t+d·w+m·x))`. The six-vector `m` contains the integer coefficients of the unknown phases. Its one-norm is 0, 1 or 2. The verifier forms the real six-row Jacobian for the correction at the center and rounds its rational approximate inverse onto a grid of spacing `2^-40`, obtaining `Y`. All subsequent inequalities check this particular matrix. Let `u = YF`. For a scalar component of `u`, let `C` be the sum of `|z| ‖m‖₁²` over the exponential terms, where `z` is the pair of entries of the selected row of `Y` acting on the real and imaginary parts of the equation.

- The bound `A` for `|u(w,0)|` uses the absolute center value, the Euclidean norm of the four-variable gradient and the Frobenius norm of its Hessian. Their coefficients are collected before taking norms. Each term contributes a Taylor remainder at most `|z| δ³/6`, where `δ = r ‖d‖₂`.
- The bound `B` for the row sum of `I − ∂u/∂x(w,0)` uses its center values and the Euclidean norms of its gradients in `w`. The second-order remainder for each term contributes at most `‖m‖₁ |z| δ²/2`. Moving throughout the correction cube increases the bound by at most `Cρ`.
- For the sampled exponential, the uncertainty in each weighted real or imaginary coefficient is at most `e (|Re z|+|Im z|)`. Both checkers include this uncertainty through the quadratic Taylor terms. Each square root used for a norm is rounded upward with integer arithmetic.

For every row the strict inequality `A+(B+Cρ)ρ < ρ` holds on the entire child ball. The map `x ↦ x−YF(w,x)` sends the cube into its interior with a uniform contraction factor below one. This also forces `Y` and the correction Jacobian to be nonsingular. At each parameter it gives a unique zero in the tube, continuous in the parameter. At the center the previously certified zero lies in the tube.

Orientation persists along each side. For this row order the coefficient identity is `8i det J = conjugate(Ψ) − Ψ`, where `Ψ = perm(S) det(S)² / product(S)` and `J` is the real Gram Jacobian. Replacing each real/imaginary row pair by the complex equation and its conjugate contributes a factor of `−2i`. Both implementations expand the resulting determinant and the two side signatures independently as Laurent polynomials in six variables. Their 48 nonzero coefficients agree. Nonsingularity prevents the imaginary part of the signature from crossing zero. In particular the side blocks stay invertible throughout the ball. [Upstream Gram-map identity](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/PROOF.md#22-existence-uniqueness-the-converse-and-coverage)

A changed tangent leaves the center phases and center completion intact. Setting one horizontal tangent coordinate to 64 breaks the child-ball enclosure on the first cell. Entrywise flatness of the forced corner and the full pattern inequalities remain separate obligations.

## Matching parent and child branches


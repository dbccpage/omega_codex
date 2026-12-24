---
id: "DER-191"
code: "COMP-P-NP-OVER-DECLARED-COST-MODEL"
title: "Polynomial Budgets, P and NP over a Declared Cost Model, Choice Replay for an Abstract Step System and Step-Bounded Rewriting Certificates"
stage: "07_computation"
status: "DERIVED"
status_detail: "DERIVED_CONDITIONALLY"
placeholder: "C08"
lean_module: "Computation.PolyTimeClasses"
lean_file: "../../../fm/lean/Math/Computation/PolyTimeClasses.lean"
receipt: "dag/derivations/29_computation/evidence/lean_receipts/computation_poly_time_classes_verification.json"
parents:
  - "OWE-54"
  - "OWE-01"
  - "DER-182"
children:
  - "OWE-51"
  - "OWE-52"
  - "OWE-62"
python_checks:
  - "scripts/check_primitive_difference.py"
  - "tests/test_poly_time_classes_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-191: Polynomial Budgets, P and NP over a Declared Cost Model, Choice Replay for an Abstract Step System and Step-Bounded Rewriting Certificates

## §1. Mathematical Statement

**Claim label: CONDITIONAL on tm_cost_model_laws (OWE-54).** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

DERIVED_CONDITIONALLY: In ../../../fm/lean/Math/Computation/PolyTimeClasses.lean (core-only reconstruction of 19L57G1@217130a61a1c591d42f746f7508ffa27b6f7b03b:research/natural_sections/lean/NaturalSections/Budgets.lean and of the prose of atlas/ANA-670-MARK-TO-COMPUTATION/papers/from_first_mark_to_quantum_computing_frozen.md sections 2-4 and p_vs_np_and_eth_from_genesis.md Propositions 2.1 and 6.1, which have no Lean; builds on the shared base Computation.Rewriting (TFQM@fdf9bbd6 Step, Reach, inRules); layer operational specification, no physical reading): the budgets f with f n <= c (n+1)^k for some c, k (PolyBounded) are closed under sum, pointwise product and composition (polyBounded_add, polyBounded_mul, polyBounded_comp; composition needs no monotonicity, composing pointwise bounds does: comp_bound_of_mono, countermodel comp_bound_needs_mono), and 2^n is not polynomially bounded (two_pow_not_polyBounded; growth comparison against all c (n+1)^k, measure the pointwise value, not a lower bound for any task); the 19L57G1 results are carried: Gen Linear is polynomially bounded and reaches every (n+1)^k, PolyBounded is exactly the domination closure of Gen Linear (polyBounded_iff_dominated), the parity budget is polynomially bounded but outside Gen Linear (polyBounded_without_gen_linear); generators_decide_the_class is a summary conjunction whose middle conjunct holds by definition. Over a declared cost model (CostModel: programs, a total run giving an output word and a step count on List Bool, the laws comp_out, comp_cost (additive with linear overhead kappa) and size_law) P is the languages decided (output [true]) within c (|w|+1)^k steps and NP, for a pairing function, the languages with x in L iff some y with |y| <= c (|x|+1)^k has V (pair x y) for a P-verifier V. The pairing laws are split so each theorem takes only what it uses: PairLen (pair_len) for verifier_poly_in_x, Projection (proj_out, proj_poly) for p_sub_np, PairTransport (pmap_out, pmap_poly, guard_out, guard_poly) for np_preimage and np_transport. Polynomial time gives polynomial output size (polyProg_size), composition stays polynomial (comp_poly), P and NP are closed under preimages along polynomial programs (inP_preimage, np_preimage), P is contained in NP (p_sub_np), the verifier time is polynomial in |x| on admissible witnesses (verifier_poly_in_x), and for polynomial programs f, g with g after f the identity, membership of L in P (respectively NP) is equivalent to membership of L' = L after g (p_transport, np_transport; atlas Prop 6.1, one round trip, size bounds derived). The round trip is needed: transport_needs_round_trip (P, in minModel) and np_transport_needs_round_trip (NP, in synModel, whose diagonal language synDiag is outside NP: synDiag_not_NP); the polynomiality hypotheses hf, hg are not shown to be needed, since in minModel and synModel every program is polynomial (synModel_all_poly) and in fnModel every decidable language is in P (fnModel_all_in_P). The projection law is needed for P in NP (p_sub_np_needs_projection). PEqualsNP M pair is NP subset P within the declared model; it is model-relative and holds in the degenerate fnModel (fnModel_PEqualsNP), so it is not the Clay question; the Turing-machine question needs the owed instance tm_cost_model_laws (O04) and is open, and no theorem here bears on it. The Turing machine instance of the laws is OWED (tm_cost_model_laws); since run is total, that instance must use clocked or halting programs. For an abstract step system with successor lists of length at most b, an accepting run of length at most t exists iff some choice sequence in Fin b of length at most t, replayed deterministically, accepts (choice_replay_iff_branching_reach: choice replay only, with no time bound for the replay, no bit size of the choice sequence and no link to NP or CostModel); the branching bound is needed (branching_bound_needed). For a finite rule list RL, a certificate of (position, rule index) steps is checked by a Bool checker that accepts iff its replay goes from a to b (check_iff); the certificate-check part of atlas Prop 2.1, with NP membership not stated: a certificate of length at most t is accepted iff a reaches b in at most t steps (cert_iff_reachLe), the complete certificate has positions at most |a| + t c and indices below |RL| (replay_complete_small, a numeric bound on entries), every intermediate word has length at most |a| + t c when c bounds the right sides (intermediate_length, reachLe_length; needed: length_bound_needs_rhs_bound), and the checker work in the declared measure checkWork (task: check a certificate of at most t steps; measure: per step a scan of the current word, the rule sides and the rule-list walk, plus one final comparison; upper bound) is at most t (|a| + t c + K) + |a| + t c + |b| + 1 with K = L + c + |RL| + 1 (checkWork_bound) and at most (L + 3c + |RL| + 3)(|a| + |b| + t + 1)^2 (checkWork_poly). Differences from the sources: PolyBounded is written with c before k; the NP witness bound is an explicit polynomial so that a guard law is computable; Prop 6.1 uses only g after f the identity; the atlas certificate lists intermediate words, here they are recomputed by replay; Cook-Levin and NP-completeness (Prop 2.2) are not stated. Reading InP and NP of this module as the standard classes P and NP needs the Turing instance of the laws (OWE-54) and, separately, the class equivalence (OWE-62); fnModel_PEqualsNP shows that the laws alone do not give it.

## §2. Lean Correspondence

Module `Computation.PolyTimeClasses` in `../../../fm/lean/Math/Computation/PolyTimeClasses.lean`, receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_poly_time_classes_verification.json`: 81 theorems, axiom tally Quot.sound: 2; Quot.sound, propext: 48; none: 13; propext: 18. No `Classical.choice`, no `sorry`, no Mathlib.

Main statements (DERIVED, CONDITIONAL where they use the owed premise):

- `polyBounded_add`
- `polyBounded_mul`
- `polyBounded_comp`
- `comp_bound_of_mono`
- `comp_bound_needs_mono`
- `two_pow_not_polyBounded`
- `generators_decide_the_class`
- `polyBounded_iff_dominated`
- `polyBounded_without_gen_linear`
- `polyProg_size`
- `comp_poly`
- `inP_preimage`
- `np_preimage`
- `p_transport`
- `np_transport`
- `p_sub_np`
- `verifier_poly_in_x`
- `fnModel_all_in_P`
- `minModel_not_inP`
- `transport_needs_round_trip`
- `p_sub_np_needs_projection`
- `choice_replay_iff_branching_reach`
- `branching_bound_needed`
- `check_iff`
- `cert_iff_reachLe`
- `replay_complete_small`
- `reachLe_length`
- `intermediate_length`
- `length_bound_needs_rhs_bound`
- `checkWork_bound`
- `checkWork_poly`
- `fnModel_PEqualsNP`
- `synDiag_not_NP`
- `np_transport_needs_round_trip`
- `synModel_all_poly`

All 81 theorems of the receipt are bound to this node (surjective coverage).

## §3. Admissions, Neighbours and Labelled Claims

Admissions in the DAG: `S0_lean_core_host`, `tm_cost_model_laws`.

Named modelling inputs (hypotheses or declared carriers, not Lean axioms):

- S0_lean_core_host
- declared cost model laws (CostModel: comp_out, comp_cost, size_law; PairLen: pair_len; Projection: proj_out, proj_poly; PairTransport: pmap_out, pmap_poly, guard_out, guard_poly)
- OWED tm_cost_model_laws (PLAN O04): the TM0 step count satisfies these laws with polynomial overhead; run is total, so the instance must use clocked or halting programs

Edges:

- from `OWE-54` (requires_admission): DER-191 names tm_cost_model_laws, provided by OWE-54.
- from `OWE-01` (requires_admission): DER-191 names S0_lean_core_host, provided by OWE-01.
- from `DER-182` (derives): imports Computation.Rewriting and uses Step, Reach and Irreducible.
- to `OWE-51` (motivates_bridge, OPEN): P versus NP relative to a Turing cost model: open. P and NP are defined relative to the declared cost model; the open question is stated, not answered.
- to `OWE-52` (motivates_bridge, IMPORTED): Cook-Levin: SAT is NP-complete under the Turing cost model (imported). step-bounded rewriting certificates are checked; NP membership and hardness are imported.
- to `OWE-62` (motivates_bridge, OWED or OPEN): InP and NP over the Turing cost model coincide with the standard classes P and NP. the classes are defined relative to the declared model; fnModel meets the laws and collapses them.

## §4. Legacy Differences and Falsification Boundary

19L57G1 Budgets.lean is carried in full (every result there is core-portable; its import NaturalSections is not used): PolyBounded is restated with the constants in the order c, k; polyBounded_add, polyBounded_const, polyBounded_id and the pointwise composition lemma with its non-monotone countermodel are new; the legacy word 'forced' for the operations is not used (the legacy itself withdrew it). Atlas section 2 and Prop 6.1 are prose and are restated over a declared cost model with named laws; the Turing machine instance is owed (tm_cost_model_laws). The NP witness bound is the explicit polynomial c (|x|+1)^k, not an arbitrary polynomially bounded function, because NP transport needs the verifier to check the witness length and an arbitrary Nat -> Nat bound need not be computable. Prop 6.1 assumes both round trips and size bounds; only g after f the identity is used and the size bounds follow from size_law. Atlas section 2's verifier/branching equivalence is carried only as choice replay for an abstract finite-branching step system (choice_replay_iff_branching_reach): no polynomial replay time, no bit size, no link to NP or CostModel. Atlas section 3 and Prop 2.1: the certificate lists positions and rule indices and words are recomputed; 'at most t local comparisons of polynomial-size words' is made precise as a declared work measure with an explicit quadratic bound; NP membership of the reach language in the cost model itself is not stated, since it needs the checker as a program of the model (owed with tm_cost_model_laws). generators_decide_the_class keeps the legacy name; its middle conjunct holds by definition and it is marked a summary conjunction. PEqualsNP (renamed from the first draft's PvsNP) holds in fnModel, so it is model-relative.

Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom; the statement mutations in `tests/test_poly_time_classes_mutations.py` must each fail to compile (run with `OMEGA_TEST_LEAN_MUTATIONS=1`). Nothing here is stated about P versus NP beyond the declared model, and no physical reading is claimed.

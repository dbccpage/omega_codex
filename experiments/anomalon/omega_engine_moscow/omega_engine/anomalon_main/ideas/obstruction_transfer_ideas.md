# Obstruction transfer: ideas rescued from the URoS Ascent Tower

AuthorityEffect: None. This file carries **ideas only**. No archive file was copied.
Source read: `dbccpage/omega_engine_archive@1c98ea7`, folder `uros_ascent_tower/` (2026-11-12).
Status words: DEFINITION, LEMMA (proof given here, not yet in Lean), PROPOSAL, OPEN, REFUTED.
Derivability: each item names the finite object it needs. None of them is derived in
`omega_codex` yet. That is the obligation, not a claim.

## 1. Four operator kinds, ordered by what they may do to the carrier (DEFINITION)

| Kind | Shape | Carrier | Φ law |
|---|---|---|---|
| LAMBDA | S → T | no growth; typed bridge that preserves invariants | Φ non-increasing |
| REDUCER | S → S | same carrier | Φ decreasing |
| TRANSFORM | S → S | same carrier | unrestricted |
| LIFT (META) | P → P′ with witness | explicit extension only | repair-enabling |

A lift is admissible only when:
- an obstruction is present (Φ > 0, exact), and
- internal descent is exhausted (no LAMBDA or REDUCER step lowers Φ).

The lift must:
- declare the extension,
- emit a witness, and
- reopen descent on P′.

An implicit lift is a coercion and is refused. A lift after a lift needs fresh exhaustion.

- Live homes: the DDC alphabet `omega_types::ddc_op` (E = remove the obstruction, Λ = build structure, every step logged); `omega_lifts` (no lift without a descent map); `omega_wdp::prime_algos::licensed_lift_gate`.
- `omega_lifts::lift_primitive::enforce_lift_contract` checks the Φ > 0 precondition, plus one postcondition per primitive. It is a check on two supplied numbers, not a lift license: `Ok` licenses nothing.
- OPEN: no checker for "descent exhausted" was found before a lift. That precondition is stated, not checked.

## 2. Ascent = replace a question by an exact invariant one level up (DEFINITION + REFUTED parts)

Kept: lift a problem to a level where an exact invariant decides how to route it, with a forgetful descent back down. The descent is a dispatch on the class.

Correct finite statement (LEMMA, standard):
- Let s ∈ C¹(G; Z₂) be a supplied sign cochain on a finite graph G.
- A diagonal ±1 gauge g ∈ C⁰(G; Z₂) removes every sign iff s = δg, that is, iff [s] = 0 in H¹(G; Z₂).

REFUTED, and not to be re-imported:
- "sign-free iff β₁(G) = 0". This confuses the group H¹ with the class [s]. Even-cycle (Marshall) cases have β₁ > 0 and [s] = 0.
- "2^β₁ is the cost". |H¹(G; Z₂)| = 2^β₁ counts sectors. It is not a complexity.
- "the tower dissolves the NP-hard sign problem". Computing [s] is polynomial; computing Z is not made polynomial by it.

## 3. "h¹ = 0 + ε" made exact (DEFINITION)

ε is never a tolerance. For c ∈ C¹(G; Q) with **rational** weights w ∈ Q_{>0}^E:

- the obstruction is the class [c] ∈ H¹ = C¹ / B¹;
- ε = Φ1(c) = min over φ of Σ_e w_e · |c_e − (δφ)_e|, an exact rational;
- "resolved" means Φ1 = 0 exactly.

Home: `omega_functional::phi1::ExactPhi1Certificate`, which gives the primal residual plus a dual circulation with zero gap. The Z₂ version is the integer Hamming distance to im δ.

## 4. Operands: recorded step sequences keyed by obstruction signature (PROPOSAL)

An operand is a DDC word together with:
- the obstruction signature it was recorded on (carrier kind, β₁, class coordinates, exact Φ1),
- preconditions, and
- replay evidence.

Reuse is retrieval by signature followed by replay. It is never "the model says this looks similar".

- Live homes: the schema in `.agents/skill_operads/operand_registry.json`; `omega_wdp::ddc::episode::ObstructionEpisodeV1` with `ddc_word`; `omega_wdp::ddc::motif`.
- Gaps:
  - the registry's evidence hashes are placeholders;
  - no matcher retrieves by signature;
  - no replay of an episode on another instance exists.

## 5. Levels of sameness and an exact transfer score (DEFINITION + LEMMA + OPEN)

For instances A = (G_A, w_A, c_A) and B, a comparison map can preserve:

| Level | Preserved |
|---|---|
| L1 | (G, w, c) up to graph isomorphism |
| L2 | (G, w, [c]) up to isomorphism; the representative may differ by a coboundary |
| L3 | (G, w); a different class with the same chord-support pattern up to Aut(G, w) |
| L4 | homotopy type only (same β₁); chords matched through contraction of a canonical spanning tree |
| L5 | β₁ only |

Transfer score. Weights are rational, w ∈ Q_{>0}^E, as in §3; with real weights the optimum need not be rational (a triangle with unit cycle discrepancy and every weight √2 has Φ1 = √2). Write D(c, φ) = ‖c − δφ‖_w. Then D₀ = D(c_B, 0) is the unrepaired defect, D_τ = D(c_B, φ_τ) is the defect after replaying τ_A on B, and Φ1(c_B) = min over φ of D(c_B, φ) is the optimum. Outcomes are typed. Only the first one carries a number:

| Outcome | Condition | Value |
|---|---|---|
| SCORED | D₀ > Φ1(c_B) | S = (D₀ − D_τ) / (D₀ − Φ1(c_B)), a **signed** rational with S ≤ 1 |
| NO_HEADROOM | D₀ = Φ1(c_B) | no score. Report D_τ − D₀ ≥ 0, which is 0 iff the replay kept an optimum |
| REFUSED | the replay does not type-check | no score |

- S ≤ 1 follows from optimality, because D_τ ≥ Φ1(c_B).
- S < 0 means the replay made B worse.
- S ≥ 0 needs the extra condition D_τ ≤ D₀, which replay does not guarantee.
- NO_HEADROOM does not mean the obstruction is absent; Φ1(c_B) may be positive. It means the starting point was already optimal.

Counterexamples (unit-weight triangle, edges (0,1), (1,2), (0,2), with (δφ)_uv = φ_v − φ_u):
- **Negative score.** c_B = (2, −1, 2), φ_τ = (0, −2, 0) gives D₀ = 5, Φ1 = 1, D_τ = 9, so S = −1.
- **No headroom.** c_B = (0, 0, 1), φ_τ = (0, 1, 0) gives D₀ = Φ1 = 1 and D_τ = 3. The replay made B worse, but it has no headroom to score against.

(From the RGB review of PR #1632, 2026-11-13. Rechecked by hand.)

**LEMMA (class invariance).** If c′ = c + δψ, then Φ1(c′) = Φ1(c). The minimisers correspond through φ ↦ φ + ψ, and the residual is unchanged: c′ − δ(φ + ψ) = c − δφ.

*Proof.* ‖c + δψ − δφ‖_w = ‖c − δ(φ − ψ)‖_w. Substitute φ′ = φ − ψ, a bijection of C⁰. ∎

**LEMMA (gauge transport of an optimum).** Let c_B = m(c_A) + δψ under an L1/L2 comparison map m (an isomorphism of (G, w)). Let φ_A be optimal for c_A. Then φ_B = m(φ_A) + ψ is optimal for c_B, with residual c_B − δφ_B = m(c_A − δφ_A). So S = 1, or NO_HEADROOM with D_τ = D₀.

*Proof.* An isomorphism of (G, w) preserves D. Apply the class-invariance lemma. ∎

This transports an **optimal potential**. It does **not** say that an arbitrary structural trace replays optimally. Counterexample, again on the triangle:
- Take c_A = (1, −1, 1) and c_B = (2, −1, 2) = c_A + δψ with ψ = (0, 1, 1); both have Φ1 = 1.
- The trace "set φ₁ = φ₀ + c₀₁, read from the current instance" is optimal on A: D 3 → 1, so S = 1.
- On B it gives φ = (0, 2, 0), with D 5 → 3, so S = 1/2.

A replay theorem therefore needs a proved correspondence between the trace and the gauge transport. For the trace family "canonical tree, then E, then R, then CUT on a chord", that correspondence is OPEN.

OPEN:
- how S is distributed at L3–L5, and for structural traces even at L1/L2. Measuring that is the point of the test;
- Lean statements of both lemmas.

### 5b. CycleHub, as implemented, is not a resolving lift (LEMMA, not yet in Lean)

`omega_lifts::candidate::eval_cycle_hub` keeps every original edge and claim. It adds a hub h and a spoke v–h with claim 0 for each vertex v. Every edge, spokes included, has weight 1 in `recompute_phi1_graph`. For any extended potential (φ, h):

D_hub(φ, h) = D_orig(φ) + Σ_v |h − φ_v| ≥ D_orig(φ) ≥ Φ1(orig).

Minimising over (φ, h) gives Φ1(CycleHub(G, c)) ≥ Φ1(G, c). Strict descent is impossible for this construction; this is a proof, not just "unobserved on C₃..C₁₂". It holds for any nonnegative spoke weights. It assumes `phi1_before` is the true optimum of the original instance.

It says nothing about other lifts, changed weights, a changed observation map, or descent in another functional (Γ2, for example). (Proof due to the same review. Rechecked against the code.)

It does not kill H¹ either. The construction adds no 2-cells. On a connected graph with N vertices and E edges, β₁ goes from E − N + 1 to (E + N) − (N + 1) + 1 = E, an increase of N − 1; on C₃ it goes 1 → 3. Every old 1-cycle survives.

It can also create an obstruction. A one-edge tree with claim 1 has Φ1 = 0. Adding the hub makes it a triangle whose cycle sum is 1, so Φ1 = 1.

Consequence: CycleHub is classified as a **diagnostic extension**, not a resolving lift (`is_resolving()` is false; `is_diagnostic_extension()` is true). Its contract rule is now Φ_after ≥ Φ_before, so a reported descent means an input is wrong. A lift that fills faces or changes the observer is a different operation and needs its own contract; `DimensionAddition` is the placeholder for it. (From the adversarial review of #1632, 2026-11-13. Tests: `candidate::lmin_tests::cycle_hub_is_not_resolving`.)

### 5c. EdgeSplit, as implemented, preserves Φ1 exactly (LEMMA, not yet in Lean)

`eval_edge_split` replaces edge (u, v), which has claim c, by (u, m) with claim c and (m, v) with claim 0, all with unit weight. For any potential φ, extended by φ_m:

|c − (φ_m − φ_u)| + |0 − (φ_v − φ_m)| ≥ |c − (φ_v − φ_u)|,

by the triangle inequality, with equality at φ_m = φ_v. Minimising over φ_m therefore returns D_orig(φ), so Φ1(split) = Φ1(orig).

The same argument holds for any split of c into claims c₁ + c₂ = c on two halves that carry the same weight w. The contract rule for EdgeSplit is now Φ_after = Φ_before, which is stronger than the old "Φ_after ≠ 0". (Tests: `candidate::lmin_tests::edge_split_preserves_phi1_exactly`, on every edge of C₃..C₈ and of a theta graph with optima 0, 1 and 1/2.)

## 6. Commutators of repairs (OPEN)

The tower's "Lie-algebra-like operands differing by an H¹ term" is not defined anywhere.

The smallest exact candidate: two repair steps a and b on the same carrier commute iff the cochain they produce in the two orders differs by a coboundary. The class of that difference is their commutator.

No bracket, bilinearity or Jacobi identity is claimed.

## 7. Hierarchical prompt classification (PROPOSAL)

prompt → encoding (supplied) → carrier (G, w, c) → class [c] → level L1..L5 against stored operands.

The encoding, meaning which quantity or condition becomes which vertex, is where domain knowledge lives. It is always a proposal (AuthorityEffect None) and is never derived.

PFP `PromptArtifactV1.open_obstructions` is the current, flat tag set. Levels are missing.

## 8. Burned methods (DEFINITION)

A method refuted for an obstruction class may not be re-proposed for that class without new evidence.

Home: `omega_epistemic_immune_system::anti_skill`, and antibodies.

## Worked example (L2, checks by hand)

Two triangles, one Fermi estimate and one assay table:

| | Edge claims | Cycle sum |
|---|---|---|
| Fermi, log₁₀ | people→households 0, households→pianos −1, people→pianos −2 | +1 |
| Assay, log₂ fold change | ctrl→X −1, X→X+Y −1, ctrl→X+Y −3 | +1 |

- The claim vectors differ by δψ with ψ = (0, −1, −1), so the two instances are the same class.
- "Distrust the direct edge" transfers with S = 1 by gauge transport: φ_B = m(φ_A) + ψ, with the chain potentials recomputed on B. This is the transport lemma above, not a claim about every structural trace.
- With unit weights every cut ties, so the example only shows the plumbing. Integer trust weights make it informative.

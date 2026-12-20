# OMEGA CODEX — THE SINGLE DISCOVERY SPRINT

Repository: dbccpage/omega_codex

Primary working directory:

experiments/ir_and_grsrqmbell/

Research objective:

Produce one potentially publishable mathematical result connecting
minimal compositional intermediate representations with the two-spaceship
comparison experiment.

The intended publication is a short Zenodo paper, ideally 2–4 pages.

The aspirational standard is a result sufficiently elementary, sharp,
unexpected and consequential to make Terence Tao spit out his coffee.

Do not confuse that aspiration with a requirement to claim originality.

Do not manufacture a discovery.

If the proposed result is established mathematics, identify it accurately,
cite it, and investigate the smallest genuinely stronger extension.

Do not expand into a new research empire.

One problem. One theorem. One finite witness. One independently
checkable implementation.

# PART I — Establish the actual repository state

Read the repository AGENTS.md and applicable subordinate instructions.

Use the existing atlas claim-packet and derivation workflow where
applicable.

Start from current main.

Inspect completely:

experiments/ir_and_grsrqmbell/ir_discussion_v001.md
experiments/ir_and_grsrqmbell/review.md
experiments/ir_and_grsrqmbell/lean/Aleph.lean
experiments/ir_and_grsrqmbell/lean/Aleph/
experiments/ir_and_grsrqmbell/lean/lakefile.toml
experiments/ir_and_grsrqmbell/lean/lean-toolchain

Inspect the corresponding formalizations in:

atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/
lean4/One/3.3.IrLedgerCore.lean
lean4/One/3.4.IrLedgerCounterexamples.lean

Inspect existing ownership in fm/lean/Aleph before proposing any
integration.

Do not duplicate existing owners.

Do not recreate Pre-Genesis, Genesis, MSS-n or Minus One as separate
foundational programs.

The current program is One and Aleph.

Preserve all unique historical research and counterexamples.

# PART II — Repair the standalone Lean package

The external reviewer inspected revision:

62ffb7738c6aba56a12df6ef33000fb9eb080625

At that revision, the standalone Lean files were flat, while several
imports still referenced absent subdirectories.

Examples:

Aleph.Foundation.PortGluing
Aleph.Exhaustion.Spectrum
Aleph.Exhaustion.ExtremalQuotient
Aleph.Comparison.Transport
Aleph.IR.ContextualCongruence
Aleph.IR.SemanticQuotient
Aleph.IR.NormalForm
Aleph.IR.LiftReceipt

AxiomAudit.lean also appears to reference earlier namespaces.

Verify the current state independently before making repairs.

1. Repair all stale imports and namespace references.
2. Preserve the intended module organization with minimal churn.
3. Repair stale documentation and declaration comments.
4. Correct the universal factorization documentation:

   π = h ∘ q

   when ker(q) ⊆ Θ.

5. Build from a clean package state.
6. Run all axiom audits.
7. Check all declarations for sorry, admit, placeholder proofs and
   custom axioms.
8. Preserve Lean 4.33.0 and the existing core-only dependency approach
   in the standalone package.
9. Check the corresponding integrated ANA-666 modules.
10. Report actual command lines, exit codes and declaration coverage.

Do not infer build success from historical documentation.

Do not claim that a general theorem has been mechanically established
when Lean establishes only an auxiliary lemma or an instantiated table.

# PART III — Clean and reconcile the research documents

## ir_discussion_v001.md

Treat this as historical evidence.

Do not delete or rewrite historical arguments simply because later
research corrected them.

Preserve the original research stages, failed proofs, counterexamples,
corrections and source provenance.

If repository preservation instructions require the historical file to
remain immutable, put navigation and clarification in review.md instead.

Improve navigation, section references, mathematical rendering and
separation between historical claims and current conclusions where
permitted.

## review.md

Transform this into a precise, compact research ledger.

Remove repetition and stale future-tense implementation instructions.

Preserve stable theorem IDs.

For every substantive claim, distinguish:

VALIDITY:
- LEAN_VERIFIED
- PAPER_PROOF
- FINITE_CHECKED
- ASSUMED
- CONJECTURE
- REFUTED
- OPEN

NOVELTY:
- ESTABLISHED
- REDISCOVERED
- SPECIALIZATION
- EXTENSION
- CANDIDATE_NOVEL
- UNKNOWN

Record exact Lean declaration names and paths.

Identify the difference between:

- General rewriting theorems and their application to the concrete
  port-gluing system.
- Minkowski sum identities and the full discharge-trace theorem.
- The three-history clock/spin table and a physical construction of
  those histories.
- Unary contextual congruence and its extension to arbitrary algebraic
  operations through parameterized unary sections.
- Mathematical receipt sufficiency and effective reconstruction.
- An abstract finite witness and an experimentally realizable system.

Retain all essential counterexamples.

Do not inflate the evidence.

# PART IV — The central research question

Two independently operating participants A and B undergo local physical
histories.

They may later encounter one another.

Their local histories can be forgotten only to the extent that every
subsequent admitted comparison remains possible and correct.

Question:

What is the least semantic information each participant must retain about
its own history because another participant may later compare against it?

Compare this with the least information required by a representation
that already possesses the joint history.

Determine whether there is a sharp separation between distributed
semantic memory and joint semantic memory.

The two spaceships are the physical motivation.

Aleph contextual congruence is the mathematical starting point.

# PART V — Exact initial experiment

Begin with the quaternion group

Q8 = {±1, ±i, ±j, ±k}

with its standard multiplication.

Interpret the elements as finite spinorial transformations.

Assume independently accumulated histories A,B ∈ Q8.

Hold proper-time contributions and all independent scalar phases equal
for this initial experiment.

Assume an ideal coherent reunion and an unpolarized spin input.

The interference contrast is

C(A,B) = Re(A⁻¹B).

The corresponding ideal output probability is

P0(A,B) = (1 + C(A,B))/2.

Use exact integer or rational arithmetic.

Do not assume a physical implementation until the mathematical model
has been clearly separated from its physical interpretation.

Future local controls act by

A ↦ LA
B ↦ RB.

Therefore

C_(L,R)(A,B) = Re(A⁻¹L⁻¹RB).

Let H_A,H_B be the admitted control subgroups.

The external reviewer obtained the following finite enumeration:

- H_A = H_B = {1}: 3 joint classes.
- H_A = <i>, H_B = {1}: 5 joint classes.
- H_A = <i>, H_B = <j>: 8 joint classes.
- H_A = H_B = Q8: 8 joint classes.

Both independent participants require eight distinguishable local
messages in all four cases when all partner histories are possible
and exact deterministic reconstruction is required.

Treat these as claims to verify independently.

Do not assume their correctness.

# PART VI — Prove the strongest general theorem

Define the joint observational equivalence

(A,B) ≡ (A',B')

iff

C_(L,R)(A,B) = C_(L,R)(A',B')

for every permitted continuation L,R.

Define its quotient size J.

Now define independent deterministic encoders

q_A : G → U
q_B : G → V

and a reunion decoder which must reproduce every permitted comparison
from the two encoded messages and subsequent control choices.

Determine the exact minimum possible sizes of U and V.

Compare these with J.

Begin with Q8.

Then generalize only as far as the proof remains precise.

## Candidate general framework

Let G be a finite group with a real-valued comparison function χ.

Consider

C(a,b) = χ(a⁻¹b).

Investigate:

1. Exact independent encoder lower bounds.
2. The joint contextual congruence.
3. Dependence on left and right stabilizers of χ.
4. Dependence on the admitted control subgroups.
5. The effect of noncommutativity.
6. Whether central extensions produce an unavoidable additional receipt.
7. Whether the minimum distributed and joint representations admit
   canonical normal forms.
8. Whether the memory separation can grow without bound.

Carefully distinguish:

- An arbitrary comparison function.
- A character of a representation.
- A normalized real trace.
- A faithful unitary representation.
- An operationally admitted measurement.

Do not silently substitute one for another.

An especially important question:

Can the minimum independent memory remain maximal even when the
combined observable has only two or three possible values?

The elementary equality-function example must be treated as an
adversarial baseline.

A theorem that merely rediscovers deterministic communication
complexity of equality is not a new discovery.

# PART VII — The actual physics obstruction

Ordinary spin measurements cannot distinguish U from −U when these
act on a spin state in isolation.

For coherent comparison of two arms, their relative sign may become
observable.

Investigate the following forgetting projection:

SU(2) → SO(3).

In the finite example:

Q8 → Q8/{±1} ≅ V4.

Determine exactly when that projection is adequate for all local
observations but inadequate for all future coherent comparisons.

Construct an explicit obstruction receipt:

q(A) = q(A')
C(A,B) ≠ C(A',B).

Then characterize the least additional retained information.

Questions:

- Does an individual classical rotation record lose a necessary sign?
- Is one additional binary distinction sufficient?
- Is the sign an independently composable bit?
- Does the failure of a homomorphic section matter for incremental
  compression?
- Can the central extension be represented by a cocycle correction?
- When do independent local histories require more information than
  the final relative transformation?
- What changes when future controls are restricted?

Do not confuse the standard spinor double cover with a new theorem.

The potential contribution is an exact operational memory theorem
linking future comparison demands, compositional forgetting and
independent retention.

# PART VIII — Adversarial countermodels

Attack every candidate result using:

1. Trivial groups.
2. Abelian groups.
3. Cyclic groups.
4. Elementary abelian 2-groups.
5. Quaternion groups.
6. Dihedral groups.
7. Nonfaithful representations.
8. Comparison functions with nontrivial stabilizers.
9. Restricted future controls.
10. Restricted partner-history families.
11. Independent versus joint encoding.
12. Shared reference information.
13. Unknown relative scalar phase.
14. Incoherent reunion.

Explicitly test whether the desired result is already implied by
elementary row/column equivalence of a finite communication matrix.

Determine which assumptions make the theorem trivial.

Determine which assumptions make it false.

Determine whether anything remains both correct and interesting after
those attacks.

# PART IX — Mandatory novelty audit

The preceding research conversations repeatedly rediscovered existing
mathematics under new names.

Do not repeat that mistake.

Conduct a targeted prior-art investigation covering:

- Syntactic congruences in universal algebra.
- Myhill–Nerode equivalence and automata minimization.
- Deterministic simultaneous-message communication complexity.
- One-way communication and zero-error function computation.
- Graph and hypergraph formulations of distributed functional compression.
- Group representations and character separation.
- Projective representations and central extensions.
- Quaternionic spin transport.
- Interferometry of quantum channels.
- Observability of phase in coherently controlled operations.
- Minimal sufficient statistics and compositional compression.

Find primary sources.

For every candidate theorem, state:

- Closest existing theorem.
- Exact mathematical correspondence.
- What assumptions differ.
- What conclusion is genuinely stronger, if anything.
- Whether the result should be classified as established,
  specialization, extension or candidate novel.

Provide proper citations with titles, authors, links and theorem or
page references where available.

Do not claim originality merely because exact wording is absent from
search results.

If the theorem reduces to established results, say so plainly.

# PART X — Implementation

Use the existing Lean infrastructure.

Prefer one additional Lean file:

lean/Aleph/TwoShipMemory.lean

Extend the umbrella import and axiom audit.

Prefer one independent Python checker:

check_two_ship_memory.py

Use only the standard library where practical.

The checker must:

- Construct Q8 exactly.
- Enumerate all 64 history pairs.
- Enumerate admitted future controls.
- Compute joint observational classes.
- Compute the distinct independent message requirements.
- Verify the claimed 3/5/8 quotient sizes.
- Produce explicit collision witnesses.
- Test the local rotation projection that identifies opposite signs.
- Verify the central-sign composition correction.
- Test relevant small countermodels.

The Lean file should establish as much of the general theorem as
possible without unnecessary infrastructure.

At minimum, aim to verify:

- Exact independent encoder lower bound.
- Joint quotient characterization.
- Q8 sign-loss obstruction.
- Finite cardinality witnesses.
- The specific claims used by the proposed paper.

No sorry.
No admit.
No custom axioms.
No fabricated execution receipts.

If a general theorem remains outside Lean, accurately label it
PAPER_PROOF.

Do not create another framework.

# PART XI — Research and publication decision

Produce a compact discovery assessment in review.md.

If a potentially original theorem survives the mathematical audit,
prior-art investigation and independent verification, produce:

paper.md

Suggested working title:

"How Much of a History Must Survive a Future Comparison?"

Alternative title:

"Minimal Memory for Independent Quantum Histories"

Length: approximately 2–4 mathematical pages.

Structure:

1. One physical experiment.
2. One precise mathematical problem.
3. One central theorem.
4. One smallest illuminating witness.
5. One short proof.
6. One counterexample establishing a boundary.
7. Prior art and explicit limitations.
8. Links to Lean and Python verification.

Do not include a history of the Omega Engine.

Do not include an extended foundational manifesto.

Do not claim a derivation of quantum mechanics, gravity, the Dirac
equation, or a theory of everything.

If the result is established mathematics, provide an honest research
report instead of manufacturing a discovery paper.

Do not publish to Zenodo, push, or merge without explicit authorization.

# PART XII — Final report

Return:

1. Files inspected and changed.
2. Documentation repairs.
3. Clean Lean build and axiom audit receipts.
4. Mathematical claims proved, refuted or left open.
5. Exact finite checker output.
6. Closest prior art.
7. Strongest surviving theorem.
8. The smallest explicit obstruction.
9. Whether the result is worth publishing.
10. A one-sentence T-shirt result.

Finish the authorized work autonomously.

Do not stop after writing a plan.

Do not substitute a plausible narrative for a mathematical result.

The two spaceships will meet again.

What must they remember?

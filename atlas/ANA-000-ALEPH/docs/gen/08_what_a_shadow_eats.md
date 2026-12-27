# What a Shadow Eats

> After this page you can picture a flattening (a "projection") as a shadow: it keeps some of
> what was there, throws the rest away for good, and the thrown-away part (the "leftover") is
> what limits how well you can plan from the shadow alone.

## The toy

You need a torch (a phone light will do), a blank wall in a dark room, and your two hands. Hold
the torch steady and make shadows on the wall. The shadow is a flat picture of a solid thing.
The toy is only a picture. The mathematics below does not use light, walls or hands, and the
project's formal examples are tiny (two yes/no switches, or finite lists of numbers).

## Play with it

1. Make a bird with your hand. Watch the shadow. Now change the bird: curl one finger behind
   the others where the torch cannot see it. The shadow does not change. Two different hands,
   one shadow.
2. Now try to undo the shadow. Ask a friend to look only at the wall and tell you where your
   curled finger is, in front of or behind your palm. They cannot. The shadow does not carry
   that answer. This is the obvious thing that FAILS: you cannot rebuild the hand from its
   shadow.
3. Hold your hand flat and push it straight toward the wall, keeping the shape, only moving
   along the torch beam. If you keep the torch far away, the shadow barely changes. The hand
   moved. The picture on the wall is almost still. Moving "along the beam" is the kind of
   movement the shadow cannot see. (A real torch makes the shadow grow a little as you move.
   Pretend the light comes from very far away, like the sun, and the shadow stays exactly
   the same.)
4. Cut the shadow's outline out of paper, hold it flat against the wall, and shine the torch on
   it. You get the same outline again. Flattening something already flat changes nothing.
5. Plan a move using only the wall: adjust your hand until the shadow looks right, without
   looking at the hand. Then look at the real hand. The mismatch hides in the part the wall
   could not show. The more of the hand's motion happens along the beam, the bigger that
   hidden mismatch can grow.

## What you just noticed

The shadow kept some things (the outline) and ate others (depth). The part it ate is the
**leftover**: whatever the flattening cannot show you, and cannot give back.

The flattening itself is a **projection**. It is **idempotent**: doing it twice is the same as
doing it once (step 4).

The motion in step 3 is a motion with **leftover but a still picture**. The real thing moved.
The shadow did not. A still shadow does not tell you that nothing happened.

Different hands with the same shadow are in the same **fiber**: the set of everything that
flattens to one picture.

## What the project actually establishes

| Plain statement | Status | Where |
|---|---|---|
| Flattening twice equals flattening once (on a two-switch toy: one switch is "the picture", one is "the leftover") | PROVED, theorem `retract_idempotent` | `lean4/ProjectionObstruction/Factorization/ProjectionFactor.lean` *(historical path, retired/not in current tree)* |
| A motion can write the leftover and leave the flattened picture unchanged | PROVED, theorem `leftover_with_still_picture` | same file |
| Seeing a leftover does not by itself entitle you to act: a toy engine has a positive leftover and still does not authorize | PROVED, theorem `residual_does_not_entail_authorization` | same file |
| In the paper's finite setting, the error of a differentiable approximate density trajectory is bounded by the time integral of its actual dynamical defect, times the observable's operator norm (plus an initial mismatch term) | ARGUED in the paper's classical derivation (claim PO033-C1) | Archived paper (`../../../../atlas/archive/003_projection_obstruction/080_certified_adaptive_quantum_dynamics/certified_adaptive_quantum_dynamics.md`, historical path, not in current tree) and its claim ledger |
| A Lean analogue: if the Hölder inequality and contractive propagation are assumed, a summed-residual certificate bounds the observable error. `certificate_honesty`, `certified_tolerance_satisfaction` | PROVED (as a conditional statement over an abstract carrier with natural-number norms) | `lean4/ProjectionObstruction/CAQD/LocalDecomposition.lean`, `.../CAQD/ErrorBound.lean` *(historical path, retired/not in current tree)* |
| The numerical program that plans with residuals is only a heuristic | ADMITTED: its status in the paper is `HEURISTIC_UNCERTIFIED` | the paper README in the same folder |
| A certified numerical trajectory (validated integration, quadrature control, floating-point enclosures) | OWED, listed under "Outstanding work" in the claim ledger (no OWE id verified) | claim ledger of the same paper |

For the current Codex entry, open TFQ-0606 (`../../../../atlas/atlas_claim_ledger.md#tfq-0606`, historical path, not in current tree). Its registered Lean declarations concern zero norms. The paper and the separate Lean analogues in the table have their own scope.

The paper's own sentence for the planning idea is: the bound uses the actual defect of the
trajectory, "multiplied by the observable operator norm". That is: the larger the part of the
true motion that falls outside what the approximation can represent, the larger the error you
are allowed to fear, and no more than that. The paper adds that it "does not claim to introduce
residual-based error control in general". Its historical title says "certified", but the
status of its software is `HEURISTIC_UNCERTIFIED`.

## What this does not say

- The shadow toy is a picture. The Lean statements about shadows are about two yes/no switches,
  not about light, walls or hands.
- "Error is controlled by the leftover" is the paper's bound for finite quantum systems, under
  stated assumptions (a completely positive propagator, a two-local Hamiltonian, product or
  cluster-product dynamics). It is not a general law of planning from summaries.
- The Lean version proves an implication over an abstract carrier with natural-number norms. Its
  README says it does not mechanize density matrices, continuous-time Duhamel analysis or the
  numerical solver.
- A bound is an upper limit on error, not a measured error. The task here is one observable's
  error along one trajectory, the comparison class is the approximation family the paper
  describes, and the cost measure is the trace norm of the residual summed in time.
- A formal distinction (different hands, one shadow) is not an operational recipe, and no
  performed experiment is claimed. Nothing here is about the physical world or minds.

## Try this next

Cast shadows with two torches on two walls. Does the pair of shadows pin the hand down?
(Hint: this is several observers, each seeing a projection. See the paper's "Local Green,
Global Red" material before claiming an answer.)

Or move the hand along the beam, then tilt the torch a little. The "invisible" motion starts
to show. What counts as leftover depends on where the torch sits.

## Words used here

- **Projection**: a flattening that keeps one picture of a thing and discards the rest.
- **Leftover (residual)**: what the projection cannot show and cannot give back.
- **Fiber**: all the things that flatten to the same picture.
- **Idempotent**: doing the operation twice equals doing it once.
- **Defect**: the part of the true motion that the approximation cannot follow.
- **Conditional**: true only under assumptions that are written down.

## Newer work next door (TFQM)

The sibling repository `theory_of_finite_quantum_mechanics` (TFQM, branch `origin/main`, read
only) has more material on this topic. Each item below has the status NOT YET IN THE
REPOSITORY. Paths are TFQM paths, not links.

- **Exact check of the 24 g^2 chain.** `code/rust/src/wdp/po000_24g2.md` (historical path, retired/not in current tree) (with `po000_24g2.rs`
  and `po000_exact.rs`). Exact checks of the short-time bound on seven small instances,
  including two exact counterexamples to wrong variants of the statement, and a note that
  24 is not shown to be sharp.
- **Projection transfer certificate.** `code/rust/src/functional/projection_transfer.rs` (historical path, retired/not in current tree). A
  checked statement that if flattening does not stretch distances too much, the leftover of
  one state bounds the leftover of a nearby state, and it refuses when that premise fails.
- **Projection leakage diagnostic.** `code/rust/src/functional/projection_leakage.rs` (historical path, retired/not in current tree). Exact
  rational code that measures how much a generator pushes a state out of a declared flattening.
- **Escape residual, as Lean candidate.** `lean4/ProjectionEscapeResidual.lean` (historical path, retired/not in current tree). A two-valued
  example where the motion's image and its flattened image differ, with a stated warning that
  this is a candidate and not proved.
- **Fiber as primitive difference, as Lean candidate.** `lean4/ProjectionFiberPrimitiveDifference.lean` (historical path, retired/not in current tree).
  Two things count as "same" exactly when they flatten to the same picture; change the
  flattening and the classes change.
- **Rust replication receipt.** `vendor/engine/engine_wire_primitives/receipts/alpha_projection_obstruction.txt`.
  A receipt of 24 exact checks that reproduce parts of the projection obstruction paper.
- **Outside review check.** `evidence/reviews/projection_obstruction_outside_review_2026-11-05/review.md`.
  Replays 18 checks of the v6.9.20 paper and an outside reviewer's claims, with a verdict on
  what the paper does and does not support.
- **Finite-family short-time certificate.** `code/rust/src/functional/finite_family_bound.rs` (historical path, retired/not in current tree).
  Extends the two-site short-time bound to a whole family of edges with a stated time window.

A search did not find in TFQM `origin/main` the folder `atlas/papers/projection_obstruction/` or a
notebook called "When a projection eats the leftover". They may live under another path or
branch.

## Where this lives

- [Core toy Lean file](../../../../fm/lean/Math/ProjectionObstruction/Factorization/ProjectionFactor.lean)
- [Lean root for the topic](../../../../fm/lean/Math/ProjectionObstruction.lean)
- [Adaptive dynamics: Lean error bound](../../../../fm/lean/Math/ProjectionObstruction/CAQD/ErrorBound.lean)
- [Adaptive dynamics: certificate honesty](../../../../fm/lean/Math/ProjectionObstruction/CAQD/LocalDecomposition.lean)
- Adaptive dynamics paper (`../../../../atlas/archive/003_projection_obstruction/080_certified_adaptive_quantum_dynamics/certified_adaptive_quantum_dynamics.md`, historical path, not in current tree)
- Its claim ledger (`../../../../atlas/archive/003_projection_obstruction/080_certified_adaptive_quantum_dynamics/paper_claim_ledger.md`, historical path, not in current tree)
- Main projection obstruction paper README (`../../../../atlas/archive/003_projection_obstruction/010_projection_obstruction/README.md`, historical path, not in current tree)
- [Derivation graph](../../../../dag/derivation_dag.json) (nodes TFQ-0600 and TFQ-0606)
- [Status words](how_we_know__status_words.md)

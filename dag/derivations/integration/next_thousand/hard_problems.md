# Seven problems to take separately

Each entry gives a starting point and a result that someone else can check. These seven targets remain open in the DAG.

## Tractable proof work

**OWE-3003 · Odd finite-field mutually unbiased bases.** Port the original-host theorem to native Lean. For an odd finite field of size q and a nontrivial star-compatible additive character into an involutive commutative domain, prove the linear character sum by translation and the squared quadratic Gauss sum by the invertible change of variables (x,y) ↦ (x−y,x+y). Deduce the Gram identities for the coordinate basis and the q chirp families. State separately which scalar realization gives normalized bases. DER-16303 identifies the original proof. DER-175 covers the cyclic orthogonality calculation. [Original proof registration](../ready_intake_50/README.md) · [Cyclic orthogonality](../../../../fm/lean/Math/FiniteToContinuum/CharacterOrthogonality.lean)

**OWE-3350 · Find the missing radial hypothesis.** On ℕ² take N(x,y)=x+2y and j(x,y)=x+y. The only N-unit is (1,0). Proportionality fails at (0,1). Give a substantive condition on the carrier or scalar action that produces a scaled unit for every nonzero vector. Use it to recover j(x)=j(u₀)N(x), including zero. DER-16441 already proves the implication once that representation is supplied. [Counterexample and conditional theorem](../../../../fm/lean/Math/Reasoning/FiniteGaugeIdentities.lean)

**OWE-3006 · Correct the strict ℓᵖ inequality.** At p=2, x=(2,1) and y=(2,−1) give power sums 16 for x+y and 10 for x and y combined. Recover the source theorem for the *norm* on disjoint, nonzero finite supports, for every real p>1. Prove strictness and delimit equality, then state which real-power laws the proof uses. [Counterexample and source comparison](../ready_intake_50/README.md) · [Lean witness](../../../../fm/lean/Derivations/Reasoning/ReadyIntake.lean)

**OWE-3773 · Formulate the sign decision problem on a family.** Specify an encoding of instances, certificate format, cost measure and decision predicate. Test the proposed dichotomy against the free triangle and against a zero signed mass with no weight-preserving cancellation pairing. Give an explicit certificate or a reduction for a stated family. The DAG records objections to assigning NP-hardness to an individual instance. [Historical claim map](../tfqm_pfprust_2026-11-11/units/fermion_lie-1.map.json)

## Foundational questions

**OWE-350 · Does the R7 checker justify presentation identity?** For R7's own syntax and checker, construct the two directions between a path of presentations and an explicit presentation isomorphism. Prove the composites and computation rules, or exhibit a checked model separating the two. The cubical model already supplies the equivalence for its set-valued carriers. The outstanding step is the interpretation of R7 itself. [Witnessed identity result](../../../../fm/lean/Math/WitnessedDifference/WitnessedUnivalencePrice.lean)

**OWE-200 · Transfer the separation to the Lean host.** Start with the propositional fork used in DER-16120. Give a sound interpretation of the relevant choice-free Lean 4 rules in it, including the eliminators and permitted quotient and propositional extensionality rules your fragment uses. Show which excluded-middle or Boolean-comprehension assertion fails. For the tracked-data model, extend the soundness argument to the diagonal relation with no tracked Boolean section. State exactly which host rules each argument covers. [Finite models and diagonal obstruction](../../../../fm/lean/Math/WitnessedDifference/FiniteHostPrinciples.lean)

**OWE-51 · P versus NP.** For deterministic Turing machines with the standard bit cost and polynomially bounded certificates, prove that every polynomial-time verifier language has a deterministic polynomial-time decider, or exhibit an NP language and prove it has no such decider. The existing formalization supplies definitions and reductions. This is an open research problem. [Repository definitions](../../../../fm/lean/Math/Computation/PolyTimeClasses.lean) · [Clay problem statement](https://www.claymath.org/millennium/p-vs-np/)

## Two rows that require a running engine

OWE-11000 needs an actual Woland run that re-reads each result’s terms and receipt, followed by the specified benchmark of refusal cases. OWE-11002 needs the report-descent check on real inference outputs, its negative control and the sizing rule for retained distinctions. A finite Lean fixture alone cannot supply either observation. Both rows have a separate status in the queue. [Target IDs and inputs](queue.tsv)

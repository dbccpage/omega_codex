# Notes, chunk 06: foundations_v3.md lines 1-8453

All lines read. Checks were by hand; no Python or Lean run on the source's claims.

## Best ideas worth building
- Repair selection = set-valued factorization (C06 F345, F352, F363, F364): fibre intersection test,
  hypergraph-colouring minimum, exact uniqueness criterion. Small, finite, ready for Lean.
- Congruence envelope as adjunction (-)^+ ⊣ J ⊣ (-)^- (F360), with F375 (static unique repair lifts to
  continuation-compatible) and the weak-partial countermodel (CM36) marking the boundary.
- |W|_min = |MSS(C)| and uniqueness of the minimal satisfaction polarity (F351, F362).
- Conservative lifts cannot exactify: Phi(x) <= ||rho1|| Phi^(x^) (F386, F387).
- Local/global: six carrier countermodels (v3 lines 4492-4498); phantom residual G \ im d (F394, F398).
- F420: weakest precondition exists in the language iff the union of sound ones is in it.
- F421: problem-tape Galois connection; F428: budget moves positive knowledge up, negative down.

## Errors found here and not corrected in the source range
- L1786 (F350): "acyclic (chordal)". Alpha-acyclicity is chordal AND conformal; {12,23,13} breaks it.
- L1957, L2088: prime implicate lower bound written Omega(3^n/sqrt n). Chandra-Markowsky: between
  Omega(3^n/n) and O(3^n/sqrt n). (From memory; confirm against the reference.)
- L478-494 (F340): needs s in P and target unreachable, else the family is empty, not a lattice.
- L4288 (F360): under strong partial operations (-)^+ exists only for enabledness-respecting R.
- L6422: "certificate at degree k gives k* >= k+1" needs nested repair languages (or all j<=k certified).
- L1765 (F341 example): B+1 classes only if the demand names actions; plain reachability gives 2.
- L6486 (F406): FDP = FP/(TP+FP) undefined with no firings.
- L1747: the continuation law has no termination guarantee over Q (cf. L6440).
- F358 incompressibility argument (L1978) uses a belief not reachable from the stated start.
- F379 NP-hardness uses only the identity operation: it is graph colouring, says nothing about
  continuation compatibility.

## Corrections to earlier documents (v2 ids)
- F319: undecidable c.e. does not give Pi01-complete complement (F339).
- F321 lifts are sufficient, not minimal (F341). F326 coboundary tautology (F342, F349).
- F327 divides by zero separators (F350). F329 ladder is not a total order (F343).
- F330 both auxiliary mechanisms are not necessary (F344).
- F318-S6 stands; its "canonical increment is initial for one witness" does not (v3:F337).

## Refuted inside the range (keep with countermodels)
F372/F377 history carrier (F388); F381 lifting criterion (F392); F384 four-condition commutation
(replaced by the narrower F398); F353 protected filtering (F366); SHA-256 injectivity (F413).

## Flagged by later review but only partly repaired (REPAIR)
F402, F403, F406, F408, F410, F401, F399.

## Hardest open items
- Carrier/operational/generative synthesis without a supplied lift or extension language.
- Continuation-compatible minimum refinement under partial or nondeterministic semantics.
- Multiscale towers and stability of MIS/MSS hypergraphs under perturbation (L08, L14).
- Prompt 021 (L7816-8453): certifiable knowledge lattice, sound schema generalisation, convergence.
  The prompt continues past line 8453 (next chunk).

## Not settled
- DDC, Prime Triad, immune-system contracts and textbook claims are reports about files I did not
  open (EXTERNAL or REPAIR). Source "CHECKED in Python" statements were not replayed.
- F358 EXPTIME and F410 limit statements accepted only as standard literature, not re-proved.
- Lean search was bounded: only GradeTwoAgentSix.lean:15,28 matched (static kernel-meet, F393/F389).
  No claim of novelty follows from an empty search.

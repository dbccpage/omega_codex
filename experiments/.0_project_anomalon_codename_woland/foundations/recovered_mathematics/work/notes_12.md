# Chunk 12 notes (keys are C12-*)

Read in full: 1_gemini_neon_xhigh, 1_hy, 1_solarmini, foundations_review_0.
No Lean toolchain here: every Lean verdict is by inspection only. Python checks were run from scratchpad copies.

## Best ideas to build
1. C12-013: T_u=T_v is exactly two-sided context equivalence for overlapping count of p (any alphabet, m>=1), with explicit separators p[:s] and p[q:]. Proof checked. Instance of thetaFam_largest.
2. C12-021: no fixed-width border summary handles greedy non-overlapping 00 (0^2k vs 0^(2k+1)); a 2-state transducer does.
3. C12-070+C12-068: a minimal certificate J for an intersection injects into Y\W; minimal inconsistent size n forces |Y|>=n.
Also: C12-073+C12-074 (uncertainty regions, exact iff endpoints admissible), C12-080, C12-077, C12-062, C12-046.

## Errors found
- h:158-176 baseline program returns 0 on the headline instance for every n (ran it); walrus syntax error too.
- h:212-621 harness crashes in synthesize (ran --demo, --race). h:91 wire line malformed.
- f:473-474 (adeq13, cases c1,c2) and f:481 (adeq23 c2): chosen common answers are not acceptable; f:506 ill-typed hall. The author's self-check missed these.
- f:96-106 'by decide' on a Prop def without Decidable instance. f:272-300 forall-curried vs product type mismatch in labeled_tag_iff and both self-conflict proofs.
- f:253,307,339 etc use by_contra with only 'import Lean' (likely Mathlib-only; not verified).
- f:819 theorem name says the reverse of what it proves. f:936-938 y0 where bound yold meant.
- f:50 flags a count conflict that does not exist.
- g:601 shadow-forcing theorem has factorization direction reversed and a false act-invariance clause.
- g:709 circulant speedup compares to a strawman; R3's audit did not catch it.
- s:518 '5 buckets' is 3. s:590 'without knowing KMP' false: kmp_tmap is a supplied candidate (s:719).
- h:965 quotes 2D duality for a 1D formula; h:969 strip rank claim false at zero coupling.

## Corrections to earlier documents
- R2 'T_v equivalently border summary' refuted (g:1550). Investigation 003 row 7b refuted (f:38).
- P*,N* disjointness needs F nonempty (f:699). 'Least adequate partition' must be coarsening-order (f:39).
- s:421 objection to witness 001/101 is wrong; s:528 corrects it.

## Reproduced by me
- s R3 script output identical (117684 / 67711 / 12324; 19e12). s harness table matches.
- Shape counts: m=3 11 vs 19; m=4 19 (8 patterns) or 20 (8) vs 71.

## Hardest open / missing
- foundations_review_0 is truncated at line 1308 mid-sentence: files 3, 4, 5 and final file 2 do not exist there.
  Their headline claims (epsilon_min=1/10, parity tree bound, Lawvere, search completeness) are ledger rows only.
- CHSH 1/10 needs the table and attaining weights from the originating document.
- CM1 needs anchor/missingTag definitions.
- Not settled: whether listed Lean files build; the gemini race (aleph38 package absent).
- Minimal summary size for the Ising strip (rank of the actual context matrix).

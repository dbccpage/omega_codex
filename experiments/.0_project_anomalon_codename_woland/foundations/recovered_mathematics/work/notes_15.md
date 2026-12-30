# Chunk 15: convergence_001.md (1-4920), foundations_v0/AnomalonTransfer.lean (1-109)
## Worth building
1. L_eff = L_coh+M_int+M_loop for unitary atlases, with the diamond-corrected zero-mass criterion (465-502, 1018-1047).
2. Elimination forces new structure: K_{1,4} has a two-line certificate (singletons 2C=4, cuts 2C=6) (1481, 1952).
3. Valid demand dependencies = hitting sets; least one iff every edge contains a singleton edge; then metric Lipschitz bounds follow (2680-2709).
4. Exact q(OR_n)=ceil(log2 n)-1 by one explicit quadratic (4816-4862; lower bound external).
## Errors, mine unless tagged
- L508-514 with 4180: Sem(L1) claimed = "OBDD_d" (never defined in the surviving text). If it means operator block diagonal dominance, false for d>=2: hub block I, two neighbours coupled by -diag(1,0), -diag(0,1): dominant, but L1 needs hub block >= 2I. Not entered as a claim because the definition is missing.
- L4228: projected PSD cone need not be proper (D={sigma_z} gives all of R). L4229: matrix-algebra "iff" is vacuous/false.
- L4290: crossover N* uses a weak baseline; the pure state propagates as cheaply as the reduced model.
- L4303: A1's Defect1 is the closure's own stopping test; nothing is acquired.
- L4256: ExpB1 predictions extrapolate past a missing transition.
- L4364, L4529: by inspection, the Lean names a variable Σ (reserved) and uses by_contra (not core); module likely does not build.
- L4428: theorem named adequate_stable says nothing about stability. L2815: SLP omits U^k and general k.
- L2708: NP-hardness of minimum fan-out not given by the reduction.
- Transfer.lean L92: "precisely where" overclaims; countermodel op a b = swap01(b). Other declarations say what they claim; claim_review.md has no correction to the file.
## Corrections already in the source
N01-N37 reviews; H.1(2) needs observable-lattice height (countermodel added); H.2 minimality unproved.
## Hardest open
Continuous-symmetry exact sign cost for Schur-generated circuits; finiteness condition turning induction into refinement (4628); polynomial classes for factor/repair discovery (3379).
## Not settled
No Lean or SymPy available: nothing was built or rerun; checks are by hand. Round 002 text starts at G.2, so claims from its missing part are reported only. Existing-Lean search was minimal.

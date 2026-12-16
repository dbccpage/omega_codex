# Independent assignments

## T01 · Joint repair

Fix finite nonempty J, finite A⊂ℕ^J and r∈ℕ^J. For every f∈ℕ^J each test w returns w·f and separately [w·f>0]. Preserve both equality kernels on all f. You may use that a new generator must lie in spanℚ A and its support must be a union of old supports, jointly sufficient. Build r from 0,1, old and new generators by addition and pointwise multiplication. Capping at rᵢ+1 preserves membership, but a capped generator may have no legal preimage. Give an explicit computable bound on witnesses for each feasible capped pattern using the integer equations, with proof of termination and both directions. Test A empty with r=(1,2), then A={100,110,101}, the coordinate basis and twice that basis with r=010. Supply exact terms or verifiable exclusion certificates. No bounded failure may serve as general impossibility.

## T02 · Which identifications permit composition?

Let U_n consist of [a,b] with 0≤a≤b≤n ordered by containment. A table on 0…M is zero for a>b and monotone with values 1…M on U_M. For n=2,3 enumerate partitions of U_n with no directed cycle between distinct blocks after projecting containment and taking reachability. For k blocks test M=max(n,k) and M+1. Require equal labels exactly within blocks on U_n, unrestricted lawful tail, and L(u,v)≤L(L(x,u),L(x,v)) on all ambient triples. Classify both sizes. Give witness tables, exclusion certificates and independent cross-checks. Start with all-one, last-column M with all other valid entries one, and the kernel of [max(1,a),max(1,b)]. Distinguish restrictions from tails. No arbitrary-size extrapolation.

## T03 · An IR that survives use

Use the five component lists [], [A], [A,B], [A,B,C], [A,"B.C"] with atomic strings and display by dot joining. Parent deletes the final component, fixing empty. Count returns length. Last returns a tagged optional string. Compare a display-only IR with an IR retaining component boundaries. For each additional observation (display after parent, count, last), determine exactly which pairs split. Give all source and IR tables, prove the coarsest quotient stable under arbitrarily many parents and preserving each chosen readout, and check all 25 ordered pairs. Treat empty and an embedded dot explicitly. State precisely which source operations descend and exhibit witnesses for every failure. Limit conclusions to these paths.

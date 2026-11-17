PROBLEM. p odd prime, z of exact order p. A place-dependent step cost is any
c : Z/p x Z/p -> Z/p, c(x,d) = cost of the step from site x to x+d, kernel
K(x, x+d) = z^{c(x,d)}. Mass keeping: for all y != y', the residues
c(y, x-y) - c(y', x-y') (x over Z/p) hit every residue equally often.
At p = 3 all 486 mass-keeping costs are a d^2 + b d + f(x+d) - f(x) + g(x) with a != 0
constant. Prove or refute for every odd prime. If it holds, name the extra term that
would let a(x) vary. If it fails, give an explicit table and a finite "curvature" that
separates it from a relabelling.
SIZES. p = 3 exhaustive in the Rust test (expect 486). p = 5 by a structured search.
DONE. Proof or counterexample; Rust test reproducing 486; terms; 500-character statement.

PROBLEM. p odd prime, z of exact order p in Z[z] (characteristic zero). A place-dependent
step cost is any c : Z/p x Z/p -> Z/p, c(x,d) = cost of the step from site x to x+d,
kernel K(x, x+d) = z^{c(x,d)}. Mass keeping: for all y != y', the residues
c(y, x-y) - c(y', x-y') (x over Z/p) hit every residue equally often. Self-composition:
K K = lam K' with lam != 0 and K' again a phase kernel (every entry a power of z).
Mass keeping alone does not force a relabelled quadratic a d^2 + b d + f(x+d) - f(x) + g(x)
(a constant): at p = 5, K(x,y) = z^(x s(y)) with s = (0,2,1,3,4) keeps mass and has a
non-constant mixed difference. None of the 120 kernels z^(x s(y)) self-composes.
QUESTION. Do mass keeping and self-composition together force a relabelled quadratic at
p = 5 (and every odd prime)? If yes, prove it. If no, give an explicit p = 5 table that
keeps mass and self-composes, with a finite invariant (e.g. a non-constant mixed
difference) that separates it from the family. Say which equivalence you allow.
SIZES. p = 3 exhaustive in the Rust test (expect 486 keepers, 324 self-composing, 18 of
those translation invariant). p = 5 has 5^25 tables: search structured families
(row and column permutations, onsite phases, products with Fourier matrices) and say
exactly what was covered.
DONE. Proof or counterexample; Rust test reproducing the p = 3 counts; terms;
500-character statement.

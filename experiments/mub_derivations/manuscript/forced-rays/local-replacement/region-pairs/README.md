# Two products of phase regions on two Fourier–Diţă tiles

For each reference pair in either row, any two completing orthonormal bases have a cross pair of rays with squared overlap separated from 1/6 by the stated strict gap. The perturbation may vary independently by ±3/2000 in **each real and imaginary entry of the unscaled matrix**, including its first row and column. The phases of the dephased flat rays and the two parameters are measured in turns. [Supplied two-page note](mub-two-region-pairs.pdf) · [Revised paper, §§5–6](../paper.pdf)

| Closed tile | Parameter a | Parameter b | Labels | Candidate six-cliques | Unordered pairings, including diagonals | Strict gap |
|---|---|---|---:|---:|---:|---:|
| Reflected active leaf | [−7/128, −5/96] | [11/96, 15/128] | 51 | 12 | 78 | > 1/40 |
| Near Fourier | [−1/4096, 0] | [0, 1/4096] | 68 | 310 | 48,205 | > 1/64 |

The near tile contains a=b=0. Consequently the second row also applies to **any ordered normalized reference matrix within maximum column Euclidean distance 3/5000 of the Fourier center**. Multiplying a column error by √6 bounds every unscaled real and imaginary entry error by 3√6/5000 < 3/2000. The center agrees with the usual six-point Fourier matrix after row and column permutations. For r=3r₂+r₃ and c=3c₂+c₃ use indices j=3r₂+2r₃ and k=3c₂+4c₃ modulo 6. Then jk equals 3r₂c₂+2r₃c₃ modulo 6. The same permutations transport both proposed completions. This neighborhood uses the two products in the second row.

## Which witness travels?

Each candidate six-clique is read by its four incidence bits for L₁, R₁, L₂ and R₂. The counts in the order 1100, 0111, 1011 are (3, 9, 0) and (86, 160, 64). If a basis has type 1100 it can supply either side of the first product. Every other candidate hits at least one side there. In the remaining case both bases hit both sides of the second product. The strict bound on each whole product then applies to the selected rays. [Label lists and counterexamples](regions.json) · [Exact bounds and counts](edge-results.json)

For two labels in a fixed order, subtract their five phase intervals endpoint by endpoint, using the lower endpoint of the second minus the upper endpoint of the first for the lower difference. Prepend the zero difference in coordinate zero. Write S for the sum of the six resulting phasors. Then |S|² is 36 times the squared normalized overlap. For a direction θ, add lower and upper bounds for cos(2π(Δⱼ−θ)) on the closed intervals. This bounds the projection of S. Periodic extrema at whole and half turns are included.

With N equally spaced directions take L to be the maximum of zero and their lower bounds, and U the largest upper bound. The direction nearest to a nonzero S makes an angle of at most π/N with it. Thus L ≤ |S| ≤ U/cos(π/N). Exchanging label order conjugates S and preserves its magnitude. Both implementations evaluate in increasing label order and use that same bound in either orientation of a product.

The 64-direction reconstruction also intersects |S|² with the enclosure of 6 + 2 Σⱼ<ₖ cos(2π(Δⱼ−Δₖ)). The possible-unbiased edge counts fall from 864 to 544 and from 1,309 to 676. Possible-orthogonality counts fall from 218 to 212 and from 652 to 644. The verifier enumerates both the original and refined six-cliques and compares the complete lists.

**One shared grid of 32 directions suffices for the local theorem.** Use θₖ=(k+1/2)/32. The projections alone give all the candidate cliques and certify every requested product. The minimum guaranteed gaps across the two products are greater than 0.0250865 and 0.0163617, respectively. The Python replay uses integer square roots and half-angle identities. The independent Lean executable uses rational cosine Taylor polynomials and a bracket for π certified numerically by alternating sums in Machin’s identity. [Python verifier](../region_pairs.py) · [Lean integer verifier](CheckDirections.lean)

## Why one product fails on these masks

A certified product L×R must have every cross pair outside the refined possible-unbiased graph. To handle every unordered pair of candidate six-cliques, it must handle (C,C). Thus every candidate C must meet both L and R. On each tile we provide two left candidates A,B. For each of the 36 choices x∈A and y∈B, a listed right candidate consists entirely of labels possibly unbiased to x or y. If x and y belonged to L, that candidate could not meet R. Two right candidates suffice on the reflected tile and seven near Fourier. The lower bound uses all candidate cliques as the task and the pinned 64-direction edge relation as the criterion for a certifiable overlap. Some graph cliques or edges could be unrealizable by actual bases. This accounts for exactly what the count of two measures. [Witness lists](regions.json)

## Continuous coverage and the formal boundary

The C++ traversal starts at the entire closed five-dimensional phase cube. It accepts a cell by containment in a label or by a strict column exclusion. Each split covers both endpoints. It also checks total dyadic volume, the tree counts and that every label was used. The reflected counts match both numbers in the supplied note. Two independent near-Fourier enclosures verified the full tile with different terminal counts. The note does not specify its 36 near-Fourier collar rectangles. [Coverage proof, counts and controls](COVERAGE.md)

Lean 4.33.0 checked the two-case implication and exclusions from it, with `propext`, and the conditional quartet-landing theorem with `propext` and `Quot.sound`. It also executed the independent 32-direction arithmetic verifier on both datasets. The real phase-difference bound and the link from the C++ traversal to a Lean `CertifiedRay` remain mathematical and computational inputs to the Mathlib integration. The existing `checkEdgeCompleteness` accepts the original Cartesian interval comparisons. [Two-case proof](TwoProducts.lean) · [Four-basis landing theorem](QuartetLanding.lean) · [Pinned edge checker](https://github.com/dbccpage/omega_codex/blob/68bf90c0f9fe2a04ff6f778a1254cb29b6b5d90f/fm/lean/MUB/CoverTreeSoundness.lean#L601-L625) · [Pinned slice theorem](https://github.com/dbccpage/omega_codex/blob/68bf90c0f9fe2a04ff6f778a1254cb29b6b5d90f/fm/lean/MUB/ReflectedSlices.lean#L257-L271)

For a hypothetical quartet one covered transition Hᵢⱼ suffices among the six with i<j. A common choice of basis gauges gives HᵢⱼHⱼₖ=√6 Hᵢₖ. Changing the phase and ordering of the columns of basis i by a monomial Mᵢ changes Hᵢⱼ to Mᵢ*HᵢⱼMⱼ. The same Mⱼ must appear in both factors for the intermediate gauges to cancel. Proving that every quartet lands is the open global step.

## Run the checks

From this directory, in the repository or the unpacked replay bundle, use Python 3.12 or later, a C++17 compiler and Lean 4.33.0. These commands read the pinned source files and run offline.

~~~sh
python -B -O ../region_pairs.py
python -B -O test_regions.py
python -B replay_coverage.py
python -B check_lean.py --lean /path/to/lean
~~~

The raw label sources are `fm/lean/MUB/dita_torus_lean_slice.json` and `code/rust/math/mub_n6_cover/tests/fixtures/dita_fourier_tile.json`. The reflected collar comes from `fm/lean/MUB/ReflectedSlices.lean`. All three blob hashes at the research checkout agree with the supplied revision. The edge and cover drivers authenticate the file bytes before use. [Pinned repository](https://github.com/dbccpage/omega_codex/tree/68bf90c0f9fe2a04ff6f778a1254cb29b6b5d90f)

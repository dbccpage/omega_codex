# A common ray region for MUB(6) seeds 2312, 2343, 2206 and 1912

[Current two-page proof](../../manuscript/forced-rays/mub-forced-cap-two-page-proof.pdf) · [Earlier three-seed argument](one-page.md) · [Fourier witness](../fourier-eight-rays/README.md)

**Statement** Every orthonormal basis unbiased to the reference pair represented by seed 2312 has a ray in one fixed phase region. Two such rays have squared overlap at least 1042837849/1792336896. Consequently a pair in this seed cannot extend to a quartet. The same region works unchanged on seed 2343. Expanding its five half-widths by seven grid units gives a single region that works on 2312, 2343 and 2206. Increasing only the second enlarged half-width from 15 to 16 covers seed 1912 too and retains a common squared overlap floor of 1289456281/7169347584 > 1/6. A separate calculation on 2312 binds the actual side solutions throughout the 16 child cells to the hypotheses of the published flatness theorem.

**Holds On (Terms)** The quartet tests use the Cárdenes Wuttig–Tindall (CWT) original seed records, their whole-ball enclosures and their Stage C error bounds. The corner calculation uses Omega’s labelled Gram solutions of that same seed and the cited upstream weighted-defect theorem.

**Discharges / Extends** A single graph on the unsplit seed suffices for its quartet exclusion. The side calculation identifies both actual roots of one quadratic at each parameter and hence gives flatness of the forced corner on the stated theorem terms.

**Counterexamples / Excluded Scope** Child addresses 0000 and 0010 agree on the other three bits and have different recorded leaf verdicts. Within 0010 the third bit is fixed while both pattern verdicts occur. Those examples obstruct recovery of a finer answer. The seed 1912 graph still has six-cliques after the original and uniformly enlarged cuts. The second-coordinate widening removes all of them. On the regenerated CWT enclosures, the pattern replay excludes 192 patterns and proves a symmetry implication for 23. Independent verification of the supporting analytic enclosures and the atlas-wide coverage remain open. [Seed 2312 pattern derivation](pattern-derivation.md)

**Lean / Rust / Receipt Pointers** Python and Rust checked the saved outside graphs independently. The corner calculation replays Omega geometry in Python and checks explicit Laurent identities. Its last implication uses CWT’s published Lean statements. There was no new Lean compilation or axiom audit in this run. [Parent graph receipt](../../documentation/seed-2312-fixed-cap/parent.jsonl) · [Independent checks](audit.json) · [Side receipt](side-bridge.json) · [Address receipt](leaf-projection.json)

## 1. A phase region that two unbiased bases cannot both meet

Fix the first component of a flat unit ray to be real and positive. Measure the other five phases modulo one turn in units of 1/192. Let K be the closed box with circular center (128, 14, 0, 126, 114) and half-widths h = (8, 8, 22, 6, 4). A ray in K represents an actual vector up to global phase.

For two rays in K the wrapped phase differences in radians satisfy |δⱼ| ≤ 2π(2hⱼ/192), with δ₀ = 0. Using cos(t) ≥ 1 − t²/2 and π < 22/7 gives

~~~text
Re Σ exp(iδⱼ) ≥ 6 − 2(22/7)² Σ (2hⱼ/192)² = 32293/7056.
|⟨x,y⟩|² ≥ (32293/(6·7056))² = 1042837849/1792336896 > 1/6.
~~~

To show that a completing basis must meet K, regenerate Stage C's cover of all rays on the original seed. Of its 13,473 surviving closed bins, 182 lie wholly inside K. Keep every other bin, including every bin that crosses its boundary. Cluster these 13,291 bins and retain all direct possible-orthogonality edges. Each cluster has radius r < 1/8 turn in the mean-zero phase norm. After aligning phases, any two members have squared angular distance at most (4πr)², so the real part of their unnormalized overlap is at least 6 − (4πr)²/2 > 0. An orthonormal basis avoiding K would therefore occupy six distinct pairwise adjacent clusters.

The graph has 551 vertices and 21,373 edges. Python searched ordered neighbor intersections. Rust independently counted six-cliques by completing triangles. Both found zero. Adding the missing edges on six vertices made both checkers detect a clique. Before the cut the conservative graph did contain a six-clique. That clique is a set of possible labels. It carries no existence verdict for a basis. [Gridding and orthogonality predicates](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/proof/atlas/stagec.py#L124-L204) · [Whole-ball enclosure and numerical terms](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/proof/theorems/TC_triple_classification/family_neighbourhoods/PROOF.md#L7-L33)

I selected K after examining the 16 child covers, then held it fixed and reran the test on the unsplit parent. The parent run reads no child records, root proposals or pattern verdicts. The same region also passed separately on all 16 children. The sum of their bin counts counts occurrences across child charts. The optional uncut two-clique control stopped at its 5,000,000-step cap on direct edges. Its result is inconclusive. The upstream two-clique search and other filters provide a separate route. [Discovery output](../../documentation/seed-2312-fixed-cap/seed2312.jsonl) · [Child graph receipts](../../documentation/seed-2312-fixed-cap/fixed-cap.jsonl) · [Upstream graph search](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/proof/atlas/STAGEC.md#L117-L125)

## Where the same observation travels

The neighbor test fixes the center and half-widths learned on 2312. It selects the three nearest other seeds with the same gauge and orientation before reading their graphs. Distance is the sum of squared wrapped differences of the 25 dephased interior entries of the labelled 6 × 6 center, in radians. Floating-point distance chooses which exact records to try. Every selected record then goes through its own whole-ball check. The full graph before the cut had a six-clique in all three cases.

| Neighbor, nearest first | Original cap | Enlarged cap |
| --- | --- | --- |
| 2343 | Forces a hit | Forces a hit |
| 2206 | Six-clique survives | Forces a hit |
| 1912 | Six-clique survives | Six-clique survives |

For the second pass, add the same integer to every half-width while keeping the center fixed. Seven units are the largest uniform increase for which this cosine bound still exceeds 1/6. At seven the bound is 2413658641/12745506816, about 0.18937. At eight the bound is 27867841/199148544, about 0.13993. Any seed certified with the original cap already hits the enlarged one by inclusion. The independent Rust count on 2206 fell from 233,723 outside six-cliques to zero. For 1912 it fell from 57,477 to 1,461. [Unchanged-cap results](../../documentation/seed-2312-fixed-cap/neighbors.jsonl) · [Enlarged-cap results](../../documentation/seed-2312-fixed-cap/neighbors-expanded.jsonl) · [Independent graph counts](audit.json)

countermodel: The uniformly enlarged outside graph for 1912 contains the six mutually adjacent vertices 242, 331, 581, 923, 1021 and 1280, with zero-based vertex indices.

obstructs: Absence of an outside six-clique cannot certify a forced hit in this graph. Its edges record possible pairwise orthogonality, so a surviving clique does not establish an actual outside basis.

### One more grid unit on seed 1912

Keep the center and set the half-widths to (15,16,29,13,11). The pinned CWT cover returns 44,913 bins for both cuts. All 1,461 six-cliques in the old outside graph contain zero-based vertex 1021, their unique common vertex. The extra grid unit absorbs its 14 bins. Rebuilding the widened graph gives the following counts.

| Half-widths | Bins inside | Outside vertices | Outside edges | Outside six-cliques |
| --- | ---: | ---: | ---: | ---: |
| (15,15,29,13,11) | 1,674 | 1,454 | 120,290 | 1,461 |
| (15,16,29,13,11) | 1,716 | 1,453 | 120,027 | 0 |

Every completion on 1912 therefore enters the widened box. On the earlier three seeds the smaller tested boxes lie inside it. The same cosine inequality gives the widened floor 1289456281/7169347584 > 1/6. [1912 graph receipt](seed-1912-second-16.json) · [Saved graph](graphs/seed-1912-second-16.json.gz) · [Two-cut regeneration and clique intersection](check_1912.py)

There is also an exact use of the same question in the project's canonical product triple, whose qubit factors are the X, Y and Z Pauli bases. Suppose a fourth ray had probability 1/6 on every outcome of all three product measurements. Summing the three qutrit outcomes gives each qubit sign probability 1/2, hence all three Pauli expectations vanish. The ray's qubit marginal is then I/2. A product ray has a pure qubit marginal, so every possible fourth ray would have to be maximally entangled across the qubit and qutrit. This three-number observation eliminates the entire product-ray search. Entangled rays require a further witness. [Canonical triple and its full feasibility wall](../isolated-wall/README.md)

## 2. Which question descends to the third address bit?

For each authenticated leaf, read all pattern statuses and ask whether any is CLASSIFIED. Testing all 16 coordinate subsets gives exactly eight sufficient projections, the eight containing coordinate 3, numbered from the left starting at 1.

| Third bit | Leaves | Excluded patterns | Classified patterns | Leaves with a classified pattern |
| --- | ---: | ---: | ---: | ---: |
| 0 | 8 | 28 | 0 | 0 |
| 1 | 8 | 164 | 23 | 8 |

The witness 0000 has one excluded pattern. Leaf 0010 has twelve excluded and four classified. The coarse observation predicts the deposited leaf label exactly. It supplies no pattern inequality. [Descent criterion](https://github.com/dbccpage/omega_codex/blob/bea9c590f5db92619871566a8fdab5bd5b2dd302/atlas/archive/000_genesis/001_pregenesis_mssn/lean4/Observation.lean#L36-L48)

## 3. Matching the actual two sides over each child

Write the matrix in blocks (E,B; C,D). At a parameter of a child, use B and C from the two labelled Gram solutions in Omega’s tubes. The verifier replays 32 whole-ball side continuations and 32 matches to the parent. The components are unit phases, the same four entries specify E on both sides, and the imaginary parts of Ψ(B) and Ψ(Cᵀ) have opposite, nonzero signs throughout. Here Ψ(S) = perm(S) det(S)² / ∏Sᵢⱼ. The center sign test and nonsingular Gram Jacobian give that orientation throughout the connected cell. The Gram equations give the three horizontal side moments from E and the three vertical moments from Eᵀ in the upstream convention. [Omega’s labelled, whole-cell checks](https://github.com/dbccpage/omega_codex/blob/84bbe2b1871576304c9a66c3ded32b4be4f09b4d/experiments/product_paper_ripper/mub6_classification/evidence/b2312/geometry.md#continuation-of-the-side-roots-across-each-child-ball) · [Upstream seed convention](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/lean/NoFourMUBs/L1/FlatBridge.lean#L63-L72)

The bridge expands the signature T = −Ψ for a generic normalized side on six independent unit phases. Equality of Laurent coefficients checks T + conjugate(T) = χ and T conjugate(T) = g²η. A separate expansion on the four seed phases checks that transposing E preserves g, η and χ. Thus both actual signatures are roots of the same real quadratic. Since R = 4g²η − χ² = 4(Im T)² > 0, the seed is strict. Opposite signs now select the two conjugate roots. Both side determinants are nonzero because their signatures have nonzero imaginary part. Changing the sign in the trace equation or substituting a different corner breaks the corresponding polynomial check. [Exact bridge](side_bridge.py) · [Side quadratic](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/PROOF.md#21-corner-invariants-and-the-side-quadratic)

Take ζ = T(B). These checks supply the strict seed, actual side moments, T(Cᵀ) = conjugate(ζ), root sum/product, and determinant hypotheses of W_zero. F_valid supplies its two universal circuit identities. W_zero gives the four weighted defects for these particular sides, and flat_of_W gives |Dᵢⱼ| = 1 for each of the nine entries of their forced corner. This implication applies at every parameter in each child. The upstream theorem and the computational geometry are linked here by the displayed mathematical argument. [Weighted defects](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/lean/NoFourMUBs/L1/FlatBridge.lean#L639-L651) · [Circuit identities](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/lean/NoFourMUBs/L1/FlatCheckF.lean) · [Forced-corner flatness](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/lean/NoFourMUBs/L1/FlatMatrix.lean#L235-L244)

## 4. The sign-off control

The audit enumerates all 216 histories of three named agents each signing two of four versions. Exactly 48 share one version per pair. The split is 24 eligible and 24 ineligible. The SQL groups signatures by history and version before testing for three distinct signers. It returns p for A and NULL for B. In the GRH mirror example, adding opposite signed displacements likewise erases a witness. For MUBs, Parseval makes the signed sum of row overlap defects zero even for a basis compared with itself. That self-comparison has sum of squared defects 5/6. [Runnable SQL](signoffs.sql) · [Enumeration and controls](audit.py)

## Replay

Run these commands in this directory with Python 3.12 and Rust. The graph replay uses the Python standard library and the bundled graph files. It compares the computed verdicts with the saved audit. Passing the Rust checker also verifies the exact neighbor clique counts. For seed 2312 the saved count belongs to the original cap. The enlarged cap inherits the forced hit by inclusion.

~~~sh
rustc --edition 2021 -O graph_check.rs -o /tmp/mub-graph-check
python -B audit.py --rust /tmp/mub-graph-check
~~~

For regeneration, let CWT name a checkout of NoFourMUBS at ab10f340db18562797139a8e8cd2abc72aaf9fb4 and OMEGA a checkout of omega_codex at 84bbe2b1871576304c9a66c3ded32b4be4f09b4d. The tree SHA-256 is 51469cd5125493d5af8f73ff0205b4acf455ee1d1e471fdc056941a20bdcadbc. The full atlas SHA-256 is 33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf. The certifier verifies its source manifest on import. The fixed-cap check uses Arb and the upstream guarded binary64 predicates for the cover, then exact integer graph searches and a rational overlap bound. [CWT source](https://github.com/JoeyT1994/NoFourMUBS/tree/ab10f340db18562797139a8e8cd2abc72aaf9fb4) · [Omega sources and evidence](https://github.com/dbccpage/omega_codex/tree/84bbe2b1871576304c9a66c3ded32b4be4f09b4d/atlas/papers/006_quantum_mechanics_and_gravity/006_mub)

~~~sh
python -m venv .venv
. .venv/bin/activate
python -m pip install numpy==2.2.6 scipy==1.17.0 python-flint==0.9.0
python -B fixed_cap.py "$CWT" --parent --graphs replay-graphs
EVIDENCE="$OMEGA/atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/ct/b2312"
python -B leaf_projection.py "$EVIDENCE"
python -B side_bridge.py "$OMEGA"
python -B fixed_cap.py "$CWT" "$EVIDENCE" --graphs replay-graphs
python -B fixed_cap.py "$CWT" --neighbors --graphs replay-graphs
python -B fixed_cap.py "$CWT" --neighbors --padding 7 --graphs replay-graphs
python -B check_1912.py "$CWT"
~~~

The Rust audit counts every six-clique in each neighboring outside graph. The transfer argument uses the same implication formalized in [MirrorWitnessTransport](../../../../education/002_sn/lean4/MirrorWitnessTransport.lean#L13-L18). The parent receipt includes optional uncut controls generated with --compare. The independent graph digest refers to little-endian packed adjacency rows, individually padded to a whole byte. A regenerated parent graph should have SHA-256 3720df64f63f3b691968718b66a5b44f213a051e993a56195585c55463b184b3 in that format.

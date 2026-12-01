# Go on the I Ching Board: the Two-Board Frame for MUB(6)

Status: round-5 synthesis document. Exact verifier
`mub6_iching_weyl_boards.py` (evidence `iching-weyl-boards-2026-06-11.json`);
Lean kernel-checked companion of the combinatorial layer in
`lean/Mub6Lemmas/IChingBoardCap.lean`. The frame is due to the
operator (2026-06-12); the lane's rounds 1–4 turn out to have been
playing this game already — this document names the board.

## The thesis

> The I Ching board is a 64-cell shadow of a 6-bit geometry. Go is the
> act of placing constraints. MUB6 is the question of whether a fourth
> "living group" can survive those constraints. Dimension 8 plays the
> prime-power game and wins 9–0; dimension 6's board structurally
> cannot seat a fourth Weyl group, and the fourth stone must leave
> monomial territory — where the lane has already measured its best
> possible life.

## Board A — IChingGo-8: the solved game

Hexagrams are F₂⁶ by the trigram split h = (x₁x₂x₃ | z₁z₂z₃), read as
the 3-qubit Pauli label X^x Z^z. The adjacency that matters for Go is
NOT line-flipping (Hamming-1) but the symplectic commutation rule
x·z′ + z·x′ = 0 — two different graphs on the same 64 vertices, and
the game is played on the second.

EXACT result (this round, pure F₂ arithmetic): in a self-dual basis of
GF(8) (the trace form equals the symplectic form), the multiplication
classes C_a = {(x | a·x)} plus the Z-class partition the 63 non-identity
hexagrams into **9 isotropic territories of 7 stones** — 63 = 9 × 7,
no contested point. The spectral side is round 3's `_gf8_chain`: the 9
joint eigenbases are mutually unbiased and their simplices tile
Herm₀(8) exactly (the board scan's "complete (residual 0)" verdict).
A perfect endgame: d = 8 = 2³ is a prime power, the board is a vector
space over a field, and territory is what fields are good at.

## Board B — MUBGo-6: the broken board

The d = 6 phase space is Z₆², 36 cells, 35 non-identity observables.
The would-be perfect endgame is 35 = 7 × 5. It does not exist, and the
break is now quantified exactly (this round, integer + exact-Q(ζ₂₄)
arithmetic, all 66 line pairs):

- **Exactly 12 candidate territories** — the full lines (cyclic
  isotropic subgroups of order 6; every abelian group of order 6 is
  cyclic, so these are ALL maximal commuting Weyl classes). By CRT each
  line is a pair (Z₂-line, Z₃-line) ∈ 3 × 4 — a bijection.
- **The seam**: the 11 points of non-maximal order are where
  territories collide — each order-2 point lies on 4 lines, each
  order-3 point on 3, each order-6 point on exactly 1
  (12·5 = 24 + 24 + 12).
- **The capture dichotomy** (exact, spectral): two lines that share a
  seam point yield eigenbases with cross-overlaps in {0, m/6} — some
  stones of one group sit with ZERO liberty against the other
  (cross-trace 0 is maximal bias, the opposite of unbiasedness; with
  entries in {0, m/6} and row sums 1, zeros MUST occur for m ≥ 2).
  Two almost-disjoint lines yield exactly unbiased bases (all 36
  cross-traces = 1/6). No exceptions among the 66 pairs.
- **THE CAP** (the headline, CRT pigeonhole): pairwise almost-disjoint
  lines need pairwise distinct Z₂-projections, and Z₂² has only THREE
  lines. So the Weyl/monomial game seats **at most 3 living groups**;
  there are exactly **24 maximal triples** and zero 4-cliques.
- **One game up to symmetry**: SL(2, Z₆) (order 144) acts transitively
  on the 24 triples (GL(2, Z₆) likewise) — there is exactly ONE maximal
  Weyl placement modulo the board's symmetry, and under the
  Good–Thomas/CRT relabeling Π = [0,4,2,3,1,5] it IS the canonical
  triple {Z₂⊗Z₃, X₂⊗Q₀, Y₂⊗Q₁} (verified ray-exactly).

## The fourth stone

The fourth living group must leave Weyl territory. The lane has already
measured what awaits it there:

- Any aligned-product fourth stone caps at **4/5** (the product-ceiling
  law, rounds 1–4, three out-of-sample confirmations) — entanglement
  across the 2×3 seam is forced.
- The best stone anywhere in Bloch space reaches exactly
  **W = (88+3√6)/100 ≈ 0.9535** — attained (round-2 theorem), at
  exactly **72 placements** (round-4 census), locally unbeatable
  (round-4 certificate: f < W within angle 37/13440 of the witness,
  closed ball). The fourth group holds ~95.35% of one liberty and
  never forms a second eye: permanent atari, measured.
- The seki state exists and is exact: round 3's mixed shadow
  ρ* = diag(¼, ½, ¼) on the joint eigenbasis achieves perfect
  unbiasedness (Φ = 1) — but only by refusing to be a stone (rank 3).
  Mutual life without territory.

## The dictionary (sharpened by the rounds)

| Go | MUB6 (measured object) |
|---|---|
| board | Z₆² Weyl phase space / Herm₀(6) Bloch space |
| stone | rank-1 projector Q_v (a "pure" placement) |
| living group | MU basis = isotropic line (Weyl) or 5-simplex (Bloch) |
| liberty | residual feasibility f(v) |
| two eyes | f = 1 (a genuine fourth MUB vector) |
| atari | f ≤ W < 1 (the wall) |
| capture | cross-overlap 0 (seam-sharing lines) |
| ko | the g-orbit / gauge phases (round 2) |
| seki | the mixed shadow ρ* (lives only at rank > 1) |
| the unplayable winning move | a 7-basis endgame, 35 = 7×5 |
| komi | the entangled advantage (8+3√6)/100 over the product ceiling |

## Honest scope

- The cap-at-3 theorem is about WEYL (monomial/stabilizer) territory.
  MUB(6) itself — whether three NON-Weyl-aligned living groups can be
  beaten by a fourth anywhere in state space — is the open problem; the
  lane's wall results are the quantitative frontier of exactly that
  question after the canonical triple.
- The affine-plane-of-order-6 analogy (Euler's 36 officers) remains
  suggestive, not probative; the line-capacity pigeonhole above is the
  precise substitute that actually breaks at 6.
- Hexagram single-line-flip adjacency is NOT the game's adjacency; the
  King Wen 8×8 layout is the (upper, lower) trigram compression, while
  the Pauli reading splits the six lines into (x | z) halves.

## Next moves owned by this frame

- Lean: `IChingBoardCap.lean` kernel-checks the combinatorial layer
  (12 lines, incidence, cap-at-3, 24 triples) — the long-declared Z₆²
  board target.
- The board pair generalizes: every even non-prime-power d = 2m (m odd
  composite-free) has the same 3-line Z₂ pigeonhole — the wall ladder
  (d = 6, 10, 14, 22) is the quantitative trace of the same broken
  board; d = 12, 24 escape partially through their prime-power factors
  (k = 4 doors), exactly as the aligned-product law predicts.
- A rendered diagram of the two boards (the 8×8 hexagram board with
  its 9 territory coloring; the 6×6 Weyl board with the 12 lines and
  seam points) is a natural companion artifact.

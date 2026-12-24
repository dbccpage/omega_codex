# DER-11030. Linear pieces of the least L1 repair cost

## §1. Setting

An integer load `w` sits on the edges of a directed graph. A vertex potential repairs it, and the
cost of a repair is the sum of the absolute residuals. The least cost `φ(w)` is piecewise linear
in `w`. The question here is how many linear pieces it has when written as one maximum of linear
forms.

The synthesis of 2026-11-16 states a counting rule (document 02, section 4.2, there called G3):
the pieces are the edge labellings `y` with entries in `{-1, 0, 1}` that are conserved at every
vertex and whose zero edges contain no cycle; `φ(w)` is the largest `y · w`, and none can be left
out. This node carries part of that rule. The rule for every graph is open as OWE-9030.

## §2. What Lean checks

`fm/lean/Math/WitnessedDifference/RepairPieces.lean`: core only, no imports, axioms within propext and
Quot.sound, 18 theorems.

**Part 1, for every length `k`.**

| Theorem | Content |
| --- | --- |
| `signs_length` | there are `2^k` sign lists of length `k` |
| `mem_signs`, `signs_sound` | the listed sign lists are exactly the lists of length `k` with entries `1` or `-1` |
| `dot_le_sumAbs`, `dot_signOf` | every sign piece `s · h` is at most the sum of absolute values of `h`, and the piece that follows the signs of `h` reaches it |
| `sumAbs_is_max_of_sign_pieces` | the sum of absolute values of `h` is the maximum of the listed sign pieces |
| `dot_self`, `dot_le_length`, `piece_strict` | on the load `s`, the piece `s` takes the value `k` and every other sign piece is strictly below |
| `sign_piece_needed` | so no listed sign piece can be left out |

**Part 2, five declared graphs, each closed by `decide`.** The count of conserved labellings in
`{-1, 0, 1}` whose zero edges contain none of the listed cycles:

| Graph | Independent cycles | Count | Theorem |
| --- | --- | --- | --- |
| 3-cycle | 1 | 2, namely `(1,1,1)` and `(-1,-1,-1)` | `tri_pieces` |
| three parallel edges | 2 | 6 | `theta_pieces` |
| two triangles on a shared edge | 2 | 6 | `diamond_pieces` |
| two triangles on a shared vertex | 2 | 4 | `eight_pieces` |
| complete graph on four vertices | 3 | 14 | `k4_pieces` |

`count_not_a_function_of_cycle_rank`: 6 and 4 at the same number of independent cycles.

## §3. How the two parts meet

DER-114 gives least cost `|h|` on one cycle with circulation `h`. For `k` cycles that meet only
at vertices the least cost is the sum of the `k` values `|h_C|`. Part 1 then says that sum is one
maximum of exactly `2^k` linear forms. So a cost with `k` terms as a sum needs `2^k` pieces as a
single maximum: the count multiplies over blocks where the sum adds.

The step "the least cost of cycles that meet only at vertices is the sum" is checked in Rust on
the figure-eight and is not a Lean statement here.

## §4. Minimum: task, comparison class, cost measure

- **Task.** Write the sum of absolute values of `h` as a maximum of linear forms in `h`.
- **Comparison class.** Families of sign lists of length `k`.
- **Cost measure.** The number of forms.

Value `2^k`. Lean carries that all `2^k` are needed within that family: each is alone at the top
on one load. That no family of other linear forms does with fewer is not carried.

## §5. Rust check

`code/rust/math/information_theory/information/repair_pieces.rs` enumerates the labellings for any edge list.
It decides "the zero edges contain no cycle" by merging endpoints, so it needs no cycle list.
`code/rust/checks/checks_g07/tests/test_repair_pieces.rs` (8 tests):

- the five Lean counts, found without the cycle lists;
- further counts stated in the synthesis: diamond with a pendant triangle 12, wheel on four rim
  vertices 26, prism 28, `K₃,₃` 30, `K₅` 24, and `2^k` for `k` cycles through one vertex;
- on the five Lean graphs, for every load with entries in `-2..=2` and total at most 4: the least
  cost found by search over potentials against the largest piece value. They agree on every load;
- on ten graphs: each piece is alone at the top on its own load;
- the count is unchanged when three parallel edges are replaced by paths of lengths 1, 2, 2, and
  multiplies over blocks (6 × 2 = 12).

`code/rust/checks/checks_g09/tests/test_repair_pieces_mutations.rs` holds seven statement
mutations of the Lean module that fail to compile. An eighth candidate, reversing one edge, was
dropped: the count does not change under reorientation, so that mutant compiles.

## §6. What is not carried

- **The rule on every graph** (G3): that the labellings are exactly the vertices of the dual
  feasible set and that each is needed. Open as OWE-9030. Here it is Rust evidence on ten graphs.
- **The cactus criterion** (G1): the balanced residual has least L1 cost for every load exactly
  when every edge lies on at most one cycle. Open as OWE-9030. DER-11020 carries one graph on each
  side of it.
- **The spanning-forest lemma** used as an independent oracle in the synthesis. Open as OWE-9030.
- **Weighted prices.** The counts depend on the cost model; only unit weights are treated.

## §7. Provenance

New statements, from the Omega Engine synthesis of 2026-11-16 (document 02, section 4.2). Nothing
is copied from a legacy repository. The description of the dual feasible set of a network problem
by its vertices is standard linear programming. No search of the literature was made and no
novelty is claimed.

Admissions: `S0_lean_core_host`.

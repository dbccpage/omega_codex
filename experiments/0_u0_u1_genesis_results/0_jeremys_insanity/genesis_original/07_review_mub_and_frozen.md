# Review 07 — MUB leaf and frozen Genesis

AuthorityEffect: None.

Phases. Review, development, opposition, and arbitration below were carried out in this session on `07_mub-leaf` (`prompt.md`, `astra.md`, `nemotron.md`, receipts; `fugu.md` is absent and the fugu receipt is the limited attempt) and `08_frozen-genesis` (`prompt.md`, `astra.md`, `nemotron.md`, receipts; `fugu.md` is absent and the fugu receipt is the limited attempt). No separate lane transcript is attached.

## Review

`07_mub-leaf` asks two readers different questions about seed 2312. Astra’s reader 1 tallies the sixteen addresses. The third bit is 0 on eight leaves with no `CLASSIFIED` pattern, and 1 on eight leaves whose classified counts are `4, 1, 4, 4, 2, 4, 2, 2`. Every projection mask that keeps bit 3 decodes the recorded verdict. Every mask that drops it fails. One pair defeats the left column: `0000` has pattern `"0"` excluded, and `0010` has four classified patterns. Reader 2 then separates `0010` from `0011`: classified keys `"9","11","13","15"` against `"17"`. The third-bit report does not select a key. Halving the stored radius on address `0000` leaves the address and the status lookup in place and drops the enclosure check. Nemotron states the same projection fact and the same missing geometric evidence. This is a verdict on one seed’s recorded statuses. It is not a count of mutually unbiased bases in dimension 6.

`08_frozen-genesis` asks which part of DER-9304 can be reused. Astra and Nemotron agree on the concrete carrier. One swap of the directed edge `(0,1)` yields `(1,0)`. The same swap again yields `(0,1)`. Adding the reverse assertion raises the size by 1, destroyed stays 0, and the class count does not fall on that step. The owed direction is the only-if carrying map: a permitted reach does not, in the registered module, produce the carrying map. The general merge is not a theorem of that module. The teaching inventory uses a different checkout. The second seed remains partial, and the freeze is still recorded. Both answers say the Rust check is registered without a current execution receipt.

## Development

The chain develops the shape these two folders share with the lift fence, and it does not absorb their theorems. `triangle_gluing` enumerates the eight 2-colorings of a triangle: each edge has a local coloring, and no global coloring exists. That is the development of “a local record can be valid while the global object is not” into the chain (`triangle_local_edges_valid_but_no_global_2coloring`). `retract_off_image` is the development of “recovery on the image does not define the off-image point.” Neither function reads ball 2312, and neither function renames the edge `(0,1)`.

## Opposition

The inference “the third address bit justifies the classified pattern” is blocked by Astra’s two leaves. Both have third bit 1. Their classified key sets are disjoint, and `"9"` is excluded on `0011`. The inference “halving the radius preserves the geometric certificate because the address is unchanged” is blocked by the same-address control: status lookup stays, containment fails.

The inference “two renames return, therefore a carrying map exists for every permitted reach” is blocked by the account both answers cite. Return on `arb` is the established direction. The only-if direction has no witness in the registered module. A general claim that two renames return the start on every carrier is beyond the frozen carrier `{0,1}`.

Task for the rename lower bound, recorded here and left open as a cosmos target rather than matched: return a directed edge to its start. Comparison class: 0, 1, and 2 applications of `swap01` on `(0,1)`. Cost measure: number of renames. One rename does not return. Two do. That bound is the concrete carrier’s bound. It is not re-proved by a declaration in the copied Lean file, so the chain does not mark it matched.

## Arbitration

- Kept, and not matched: on seed 2312 the recorded binary verdict factors through bit 3, and `0000` versus `0010` is a defeating pair. The pattern key and the enclosure check do not factor through that bit.
- Kept, and not matched: on the arb edge `(0,1)`, one rename does not return and two renames do; the size gap on the concrete step is 1.
- Rejected: a MUB(6) count, a fourth-basis prohibition, or a theorem about every admissible reference pair, read off this leaf.
- Rejected: the only-if carrying map, the `Second/Cost.lean` and `Second/Rename.lean` helpers, and the general merge, treated as reused theorems.
- Still open: the cell enclosure, branch certificate, and pattern-level justification for a named key; the carrying-map converse on any carrier wider than the witnessed edge.

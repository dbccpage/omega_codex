---
id: "OWE-43"
code: "WINDOW-CAPACITY-THRESHOLD-MATCHING-CONSTRUCTION"
title: "Matching construction one below the colour-window capacity threshold at every alphabet size and radius"
stage: "09_information"
spine_rung: 4
status: "OWED"
status_detail: "DISCHARGED_PROOF_OBLIGATION"
parents:
  - "DER-100"
children:
rust_checks:
claim_hygiene: "STRICT_COMPLIANT"
---

# OWE-43: Matching construction one below the colour-window capacity threshold at every alphabet size and radius

**Checked result at DER-16115.** An executable finite walk constructs a k-symbol word with all length-(2d+1) windows distinct, for every k positive and every natural radius d. At n=k^(2d+1)+2d+1 its induced colouring separates the deep indices. Together with the carried collision above that point this gives the exact threshold. [Derivation report](../08_spine/ready_obligations_2026_11_20.md)

The original obligation and its earlier evidence follow.

## §1. What Is Owed

**Claim label: OWED (OPEN_PROOF_OBLIGATION).** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

For every `k ≥ 1` and `d ≥ 0`: a colouring with values below `k` on the carrier `{0, …, n}` at

    n = k^(2d+1) + 2d + 1,

one below the collision threshold of DER-100, whose radius-`d` colour windows at the deep indices (`d < i`, `i + d < n`) are pairwise distinct.

**What it would make exact.** With such a colouring, `k^(2d+1) + 2d + 2` would be the exact chain length from which the following task fails. Task: separate every pair of distinct deep indices. Comparison class: views that factor through the radius-`d` colour window of a colouring with values below `k`. Cost measure: the alphabet size `k` at fixed radius `d`.

Admission, until discharged: for every alphabet size `k` and window length `2d + 1`, a linear sequence of length `k^(2d+1) + 2d` over `k` symbols in which the `k^(2d+1)` windows of that length are pairwise distinct. This is the de Bruijn sequence theorem, an external classical result (IMPORTED, not carried in core Lean). Until discharged, exactness of the threshold may be cited at the carried cases only.

## §2. Why It Is Owed and What Is Already Carried

**Why it is owed.** DER-100 carries the upper half for every `k` and `d`: at and above the threshold two deep indices collide. That half is a pigeonhole count: there are at most `k^(2d+1)` windows and, at the threshold, more deep indices than that. The lower half asks for a sequence that uses every window exactly once. That is a construction, not a count, and it is carried in three parameter families only.

**What is carried (DER-100, `fm/lean/LocalStrategyCapacity.lean`).**

- The collision for every `k` and `d`: `colour_window_collision` (equal windows at two deep indices once `k ^ (2 * d + 1) + 2 * d + 2 ≤ n`) and `capacity_bound` (equal values of any window-local view).
- Radius 0, every `k ≥ 1`: `radius_zero_minimum_alphabet`, `(∃ S : LocalStrategy 0, FiniteDeclaration k S ∧ ClearsOn S n) ↔ n < k + 2`; and in the view form `local_view_can_separate`.
- Two colours, radius 1: `radius_one_separates_below_threshold`, a window-local view over a two-colour colouring with no deep collision at `n = 11`, where `11 + 1 = 2^3 + 2 + 2`.
- Two colours, radius 2: `radiusTwo_classification`, the supplied member `radiusTwoMember` clears exactly the chain lengths `n < 2^5 + 6 = 38`.

**What exists only as finite evidence.** DER-167 (script `scripts/check_sharp_observer_census.py`, Part 3) builds, for each of the 12 pairs `(k, d)` with `k ≤ 4`, `d ≤ 2`, a list of `k^(2d+1) + 2d + 1` positions with pairwise distinct interior windows (1410 windows checked by independent slicing), and finds no window-distinct colouring at the threshold in an exhaustive search at 7 pairs. The source marks the general cell open and has a finite check covering `k ≤ 4`, `d ≤ 2`.

**Length convention.** A list of `k^(2d+1) + 2d + 1` positions corresponds to chain length `n = k^(2d+1) + 2d + 1` in the Lean statements, whose carrier `{0, …, n}` has one further point that no deep window reads. The admission's sequence length `k^(2d+1) + 2d` counts the positions that the deep windows read.

## §3. What Would Discharge It

As stated in the node: a core-only Lean construction of such a colouring for every `k` and `d`, with the distinct-window statement.

Work a discharge would have to supply: a definition of the colouring as a function of `k` and `d` that Lean can reason about for all parameters (not a table checked by evaluation, which is how the radius-two member is handled); the statement that its `k^(2d+1)` deep windows are pairwise distinct; and the link to `ViewLocal` and `ClearsOn` so that the result reads as "a member of the class clears chain length `k^(2d+1) + 2d + 1`". Standard routes to de Bruijn sequences go through Eulerian circuits of the de Bruijn graph or through Lyndon-word concatenation (the script uses the latter); either needs its combinatorial lemmas rebuilt in core Lean without `Classical.choice`. No such development exists in the repository.

A countermodel is not offered as a discharge route in the node, and the de Bruijn theorem is a known classical result; the open item is carrying it, not its truth.

## §4. Admissions and Neighbours

Admission defined by this node: `de_bruijn_window_sequence_terms`.

Admissions named in the DAG: `de_bruijn_window_sequence_terms` (OWE-43).

Edges:

- from `DER-100` (motivates_bridge): The module carries the collision at the threshold for every alphabet size and radius and a matching construction at three parameter families only.

## §5. Source Provenance and Differences from the Source

Recorded in the node: 19L57G1 at revision `217130a`, `research/two_theorems/CLAIMS.md` rows TT-07, TT-07c and TT-07o. The integration record is `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`.

## §6. Limits and What Is Not Claimed

- This paper derives nothing. It records an open obligation.
- The de Bruijn sequence theorem is cited as IMPORTED. It is not carried, and this paper does not check it.
- Not claimed: exactness of the threshold at any `(k, d)` other than radius 0 for every `k ≥ 1` and `k = 2` at radii 1 and 2.
- For radius `d ≥ 3` no member of the strategy class with a view that is not constant is exhibited in DER-100.
- The threshold is a counting bound on windows. It is not an entropy or rate statement.

## §7. Discrepancies between the DAG Text and the Lean

None found. `colour_window_collision`, `capacity_bound`, `radius_zero_minimum_alphabet`, `radius_one_separates_below_threshold` and `radiusTwo_classification` are declared in `fm/lean/LocalStrategyCapacity.lean` with the statements summarised above.

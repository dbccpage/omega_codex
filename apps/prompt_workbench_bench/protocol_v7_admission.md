# Prospective fallback admission for a separate fresh comparison

Frozen before any N=60 replies, while the fixed deadline-mix calibration is
still collecting. The first deadline-mix pilot has A 11/20, B 10/20, C 17/20.
The strict sequence in PROTOCOL_V7.md remains unchanged: only A 60-70% and
B <=85% starts its main, and otherwise it ends with no main.

If that entire fixed sequence ends without a main, a separate exploratory
N=60 comparison may select from its completed deadline-mix pilots using only:

1. A majority accuracy between 50% and 75%, inclusive.
2. B majority accuracy at most 85%.
3. Minimum absolute distance of A from 65%; ties favor the earlier pilot.

Use exact integer count comparisons, not floating-point tie-breaking. Do not
select on C, malformed counts, costs, p-values or the most favorable C/B gap.
If no pilot is eligible, do not dispatch this follow-up. Preserve the original
strict-sequence stopping receipt; it must not be rewritten as a qualifying main.

Before dispatch freeze admission.json with every completed pilot manifest hash,
A/B task counts, the selection calculation and this addendum's hash. Use a new
generator seed 2026113100 and the selected unchanged quantity/deadline/margin
mix. Never reuse pilot tasks or append pilot observations to the estimate.

The model, three samples per arm, A/B/C definitions, independent grade and
strict_json functions, decoding, original win/loss rules, no-higher-overclaim
guard, accounting, mirrors and source custody remain as in PROTOCOL_V7.md.
No N=60 result exists at admission, and no main result may trigger an extension,
task replacement, model switch or rewritten success criterion.

The optional matched one-turn generic versus actual-host-feedback stage may
follow this comparison under the same separate-cost, lineage and selection
rules. It replaces neither the first attempt nor the independent oracle.

This follow-up uses the existing main/retry allowances only when the strict
main was never sent: maximum corrected sequence allowances remain $2.40 plus
the $2 prior reserve, below the user's $5 session limit. Report the relaxed
admission and exploratory status explicitly; do not call it a successful strict
calibration or a confirmatory cross-run claim.

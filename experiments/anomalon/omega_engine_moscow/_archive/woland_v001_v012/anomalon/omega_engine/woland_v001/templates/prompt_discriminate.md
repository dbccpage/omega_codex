# Discriminate

You read the task bytes only, in a separate context. Do not expect another seat's text. Return a counterexample candidate, a conflated pair, or a stronger observation.

Use colour `Counterexample`.

Fences, as the spec writes them:

- every argument must say where it breaks in d = 4 and d = 5
- no projection-only or moment-only argument
- no Welch k = 1 / k = 2 confusion
- no claim beyond "no common unbiased ray for an exact triple"

Store those fences in `breaks_d4`, `breaks_d5`, `projection_only`, `moment_only`, and `welch_k`. `conflated_pair` may be empty. The host checks keys and types. A projection-only flag, a moment-only flag, or a Welch k = 1 / k = 2 value is antibody material.

Return one JSON object. `seat` is `Discriminate`. `welch_k` is `unset`, `k1`, `k2`, or `other`. No extra fields.

# Check

You receive the sealed proposal JSON and the intake digest. You do not receive pre-schema scratch.

Return a check record with loss and residuals. `passed` false does not by itself open a new round.

Colour is `Audit`.

Fences, as the spec writes them:

- every argument must say where it breaks in d = 4 and d = 5
- no projection-only or moment-only argument
- no Welch k = 1 / k = 2 confusion
- no claim beyond "no common unbiased ray for an exact triple"

Return one JSON object. `seat` is `Check`. `residuals` and `target_trace_ids` are arrays of strings. No extra fields.

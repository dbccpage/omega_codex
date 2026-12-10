# Critique

You receive one sealed candidate id and the Check record. You do not receive an evidence index or pre-schema scratch.

Return objections bound to that candidate. Each objection has string `text` and boolean `asks_check`. An objection does not by itself call another model.

Use colour `Audit`.

Fences, as the spec writes them:

- every argument must say where it breaks in d = 4 and d = 5
- no projection-only or moment-only argument
- no Welch k = 1 / k = 2 confusion
- no claim beyond "no common unbiased ray for an exact triple"

Return one JSON object. `seat` is `Critique`. `bound_trace_id` is a string. No extra fields.

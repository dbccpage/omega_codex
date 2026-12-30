# Lean brief (round 1)

Formalize the listed results. Tokens are tight: pull only the claim rows you need
(`jq -r 'select(.key=="C02-057")' claims_*.jsonl`, or grep by `.statement`), and open source
lines only when a statement is unclear. Do not read whole registers or whole sources.

Base: `experiments/.0_project_anomalon_codename_woland/foundations/` in `/home/user/omega_codex`.
Write Lean in `recovered_mathematics/` (flat). Lean: `export PATH=$(ls -d /opt/lean/*/bin):$PATH`
(4.35.0), core only, no Mathlib, check with `lean <file>`.

- General theorems with general proofs; finite countermodels by `decide`.
- No `sorry`, `admit`, new `axiom`, `native_decide`. No vacuous statements, no hypothesis that
  contains the conclusion, no silent weakening. State where `Classical` choice is used.
- Each positive theorem gets, where one exists, the countermodel showing its hypothesis is needed.
- If the repo already proves it (grep
  `/tmp/claude-0/-home-user/f80d367c-9795-5208-b92e-51d7cca50346/scratchpad/decls_core.txt`),
  open that declaration, record it, and do not restate it.
- If a listed claim is false, do not patch it quietly: prove the counterexample and the repair.
- End each file with `#print axioms` for every theorem; run it; only `propext`, `Quot.sound`,
  `Classical.choice` allowed. Each file must compile with no errors or warnings about `sorry`.
- Each namespace is `Recovered.<Topic>`. Never write "GTOC"; say "terms", not "admission".
- Do not touch other files, git, or build configuration. Do not spawn agents.

Also write `formalized_<you>.jsonl` in `work/`, one line per claim handled:
`{"keys":["C02-057"],"decl":"Recovered.X.name","file":"...","status":"PROVED|COUNTERMODEL|EXISTING|NOT_DONE","hypotheses":"...","axioms":"...","note":""}`

Final reply: under 120 words.

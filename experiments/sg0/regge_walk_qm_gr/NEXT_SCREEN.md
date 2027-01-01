# Formula removal and Gamma38 screen

The named mathematical shorthand passed its single trial without the signed
summand formula. All three strict Gamma38 inscriptions failed the fixed
JSON-based scorer. The scrambled control also failed. The plain-English
control exhausted its 32,000 completion tokens without a visible answer.
One trial per prompt is exploratory evidence.

| Prompt | Characters | Input tokens | Reasoning tokens | Visible completion tokens | Seconds | Cost USD | Result |
|---|---:|---:|---:|---:|---:|---:|---|
| Plain English | 303 | 131 | 32000 | 0 | 145.164 | 0.0028829475 | length |
| Named shorthand | 175 | 103 | 9899 | 63 | 43.834 | 0.0008988975 | pass |
| Gamma38, one layer | 41 | 49 | 12804 | 78 | 61.913 | 0.0011604825 | format |
| Gamma38, two layers | 51 | 53 | 16424 | 194 | 80.878 | 0.0014968125 | format |
| Gamma38, three layers | 67 | 65 | 32000 | 0 | 160.772 | 0.0028814625 | length |
| Scrambled two-layer control | 47 | 54 | 6221 | 126 | 29.588 | 0.000572445 | format |

Total $0.0098930475, within the additional $0.05 cap. Visible tokens are
completion tokens minus reported reasoning tokens. Input tokens include
provider framing. No system message or external dictionary was supplied.
Each request used a fresh context, model deepseek/deepseek-v4.1-flash-1214,
Baidu, high reasoning, temperature 0.3 and no retries. Exact prompts, visible
responses, token usage, per-term checks, latency and costs are in next_screen/.

All requests target spin 2 and are scored against the same frozen exact
reference. The three bracketed Gamma38 inscriptions use only the repository's
38-character alphabet. They include a symbolic request for JSON but lack an
explicit external output schema or dictionary. Their failures combine ambiguity,
missing bindings and format noncompliance, so they cannot establish that
Gamma38 or nesting itself prevents mathematical reasoning. The scrambled
control changes the identity name and has the same two-layer shape. The
English and named prompts provide the output contract as part of the billed
user message. The historical Short reference retained the formula and passed
3/3 at 116 input tokens. Its calls were made earlier and are not paired with
this screen. The single named pass at 103 input tokens and 9899 reasoning
tokens cannot establish a reduction in inference cost.

This screen studies recall of the original instance. It makes no claim about
new-spin generalization, transfer, discovery or reliability. Lean was not run.
The direct API research driver remains isolated and is not an Omega Engine
integration. Any future integration needs the existing registry and ledger.

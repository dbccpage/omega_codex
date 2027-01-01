# Bound Symbol Game screen

All five requests used the same semantic bindings and response instructions.
The equal-spin signed-summand formula and numerical answers were withheld.
Each row is one fresh call at spin 2, with no retry.

| Inscription | Characters | Billed input tokens | Reasoning tokens | Visible output tokens | Seconds | USD | Outcome |
|---|---:|---:|---:|---:|---:|---:|---|
| Named shorthand | 78 | 260 | 8057 | 63 | 35.304 | 0.00073665 | Exact pass |
| Uppercase one layer | 10 | 242 | 10916 | 63 | 48.762 | 0.000993555 | Exact pass |
| Uppercase two layers | 16 | 244 | 9960 | 63 | 43.776 | 0.00090756 | Malformed JSON |
| Uppercase three layers | 18 | 245 | 16737 | 63 | 73.268 | 0.0015175125 | Exact pass |
| Unbound scrambled operation | 15 | 245 | 497 | 15 | 2.938 | 0.0000515925 | Correct typed refusal |

The two-layer response has an extra opening bracket. Removing that character
produces the correct numerical values, but the submitted response fails the
fixed JSON scorer. This is an observation, not a repaired pass. The negative
control returned the specified `unbound_operation` refusal for `XQZ`. That is
the expected control outcome and is not a mathematical failure. The original
scorer reports `format` for the refusal because it expects numeric output.

The shared dictionary is 442 characters, the response template 318, and the
`Inscription: ` label 13. Each inscription's length is shown above. All
components were sent on every call. The provider reports a single total input
token count including message framing; it does not provide separately billed
dictionary, template, inscription or framing counts. Their individual token
counts therefore remain unmeasured. Tokenization across component boundaries
also means separate counts need not add up to the total. The reported input
counts include all components and should not be read as inscription-only
compression. Completion counts distinguish reasoning and visible tokens.

The three symbolic inscriptions use uppercase letters, digits and brackets
from the canonical Gamma38 alphabet in `SymbolGame.lean`. The previous
formula-removal screen used the historical lowercase alphabet. Alphabet
membership here does not assert conformance to any additional packet grammar.
Both nesting and the particular spelling of the named prompt were chosen for
this screen, and the results are single trials. They do not establish
reliability or an intrinsic computational advantage of a nesting depth.

All five calls used deepseek/deepseek-v4.1-flash-1214 through Baidu, high
reasoning, temperature 0.3 and 32,000 maximum completion tokens. Total cost
was $0.00420687 of the additional $0.02 cap. The driver reserved $0.004 for
each call based on its price and length caps. Results and full visible
responses are preserved in bound_screen/. No model received prior responses,
test receipts, reference code, expected numerical answers or the formula.

The earlier 20 original receipts and six formula-removal receipts are
unchanged. `python replay.py screen/short-4-1.json` and
`python replay.py next_screen/named-2-1.json` replay their respective screens.
For failing historical responses replay prints the scoring details and exits
with status 1. Importing next_prompts or next_screen does not make calls.

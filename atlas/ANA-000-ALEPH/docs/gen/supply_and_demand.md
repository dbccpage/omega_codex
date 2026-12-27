# What makes the empty sheet change?

Start with an empty sheet. It has room to count data and list forms, instances, rules and requirements. Someone hands you a card marked 7. Under the **supply** rule, you look at the card and put it down. What will someone reading the sheet see after you do that ten times?

| Try this history on the empty sheet | Data count | Forms | Instances | Requirements |
| --- | ---: | --- | --- | --- |
| Supply 7 once | 0 | — | — | — |
| Supply 7 ten times | 0 | — | — | — |
| Count a datum twice, require 0 and 1 to differ, add a unary form, record that form on 1 | 2 | one unary form | form 0 on [1] | (0,1) |

Both outcomes follow from the same starting sheet. Every finite history consisting entirely of supplies returns its input regime exactly. The five events in the last row also replay successfully from the empty regime. The choice of which history to run is extra data. The ordinary numbers, lists, event grammar and replay rule are already in the model.

## Where does a difference become readable?

After counting the two data, ask the same unary question about 0 and 1. An empty instance list cannot tell them apart. The last event supplies the first instance that names 1. Now “does form 0 hold here?” succeeds on 1 and fails on 0. Lean also proves a general criterion: when a well-formed regime has no uniform rules, a newly counted datum is indistinguishable from a previously available datum exactly when no recorded instance mentions the latter.

Names on incoming cards have a separate rule. If a token is already present, submitting it again leaves the token record alone. Forget the token names and replay that second submission: the erased event is a bare supply and the data count stays put. Rearranging instance entries while preserving membership also preserves which data they mention.

## Who feeds back the next ticket?

G015 experiments with another kind of state. Its step accepts either one supplied demand or none. Give a pending ticket a budget of two. After each successful transition, feed the returned ticket back.

| Input to a call | Result | Increase in step and resource counters |
| --- | --- | ---: |
| No ticket | Quiescent | 0 |
| Pending, budget 2 | Returns a reopened ticket, budget 1 | 1 each |
| Reopened, budget 1 | Returns a discharged ticket, budget 0 | 1 each |
| Discharged | Quiescent | 0 |
| Already active | Refusal, same state | 0 |

With this resubmission policy, starting from a pending or reopened ticket of budget *b* and allowing *b* calls produces precisely the archived `run_budget` state. The step and resource counters each increase by *b*. The resource field counts expenditure. The ticket’s budget decreases. The proof quantifies over the supplied ID and priority; the step receives one ticket and performs no selection among competing tickets.

**Teach-back.** Which event first changes the empty sheet? Which one first distinguishes 1 from 0? In the ticket experiment, point to the input that would have to appear before the first transition could occur.

Maintained proof text (`../../../../lean4/OmegaCodexEschaton/SupplyAndDemand.lean`, historical path, not in current tree) · Compiler audit (`primitives__omega_codex_eschaton__verification__supply_and_demand.json`, historical path, not in current tree). The repository copies under `atlas/eschaton/sources/` are no longer in the tree. This proof file is not a Lake target.

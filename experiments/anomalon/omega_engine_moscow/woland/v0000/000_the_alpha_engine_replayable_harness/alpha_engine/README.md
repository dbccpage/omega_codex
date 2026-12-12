# alpha_engine (reference code)

`AuthorityEffect: None.` Independent implementation of the harness in
`../paper.md`. Deterministic, typed, standard library only.

| Module | Role |
| --- | --- |
| `kernel.py` | Six events; `Supply` is a no-op; `replay` / `certify` |
| `observe.py` | Profiles; declared separability |
| `candidates.py` | Local two-item form+instance grammar (narrower than the sealed enumerator) |
| `iso.py` | Small-regime bijections; retain-all quotient |
| `engine.py` | Proposal / evaluation / authorization; retain-all branches |
| `grades.py` | Four grades; `supports` |
| `ledger.py` | Name resolution; grade inflation |
| `gates.py` | Checker plus required injection record |
| `custody.py` | SHA-256 pins; drift fails closed |
| `refusal.py` | Exact-scope obstruction; guarded words |
| `claim_gate.py` | Finite schemas; `all_reality_derived` is refused |
| `run.py` | Demonstration receipt |

`evaluate` returns `EvalResult`. It does not emit `Tie` / `UniqueClass` /
`UniqueDelta` / `None`, does not run ledger, gates, custody, or claim
schemas, and does not record a license as an Event. `apply_delta` (not
`evaluate`) replays Impose plus a delta into a computed child for
validity and the quotient. Lean `applyAuthorized` licenses one Event,
not a Python delta. A false license or `target_class < 0` returns
`None` and does not write `node.license`. This package has no revoke
API.

`tests/test_injection.py` seeds these defects, names the object, and
recovers: grade inflation; a missing ledger evidence name; custody pin
drift; unauthorized apply; `all_reality_derived`; `AdmitForm(0)`;
`Impose` out of range; the iso search bound; `closure_pairs` with
`supply_enabled=True`; a conjecture schema that must not become
`CERTIFIED`; a quiet `FunctionGate` whose injection does not bite.

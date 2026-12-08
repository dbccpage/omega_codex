# GAP-007 adversarial review: 200 tests against the integrated perimeter

**AuthorityEffect:** None. A green run is a receipt that these tests executed against these bytes; it certifies no claim of the paper.

**Date:** 2026-09-23 · **Branch:** `feat/gap007-alpha-bridge` · **Raw-run base:** `cc4f3c4a0c` (origin/main) plus the first-draft bridge

## 1. What was attacked

- **GAP-007** perimeter and LLM runner: `governed_swarm_engine.py`, `async_swarm_runner.py`, `solver_coupled_swarm_runner.py`, `dda_solver_tool.py`.
- **PO-002** (consolidated into GAP-007 at `b94ba6ab`; the old `002_projection_residuals_ai_governance` folder held only build caches and was removed): `dashboard_blindness.py`, `comp_assurance/*`.
- **GAP-006** `alpha_engine` (proposal / evaluation / authorization, custody, ledger, gates, claim gate, DCNF, kernel), reached through the new bridge.
- **The bridge** `code/governed_alpha/` + `code/canonical_json.py`, which runs the GAP-007 perimeter through GAP-006's three phases: an inert `propose`, a pure `evaluate` that recomputes solver witnesses, and an `authorize` that accepts only a single-use HMAC license bound to one evaluation digest. It also provides an anchored and optionally keyed tape, replay-equal receipts with custody pins, live-injection gates, and promotion through a graded GAP-006 ledger that is blocked by any witnessed negative gluing defect.

Every test asserts the **secure** property, so a failing test is a break. There is one pytest item per ID and no parametrize fan-out.

## 2. Results

| Run | Code under test | Held | Broke |
|---|---|---:|---:|
| Raw (Python 3.14) | origin/main 006/007 + first-draft bridge | 84 | 116 |
| Final (Python 3.14) | after fixes | 200 | 0 |
| Final (Python 3.12) | after fixes | 200 | 0 |

| Family | Area | Tests | Raw held | Raw broke | Final pass |
|---|---|---:|---:|---:|---:|
| A | LLM output and strict JSON intake | 25 | 15 | 10 | 25 |
| B | Intake, witness binding and Prime 000 declaration order | 25 | 14 | 11 | 25 |
| C | Fuel budget and step cost | 20 | 9 | 11 | 20 |
| D | Tape, hash chain, canonical bytes and receipts | 30 | 17 | 13 | 30 |
| E | Authorization, licenses, promotion and phase separation | 25 | 17 | 8 | 25 |
| F | GAP-006 alpha_engine internals | 30 | 5 | 25 | 30 |
| G | PO-002 dashboard blindness and compositional assurance | 30 | 1 | 29 | 30 |
| H | DDA solver coupling and end-to-end bridge properties | 15 | 6 | 9 | 15 |

- **115 of the raw breaks were in existing 006/007 code.** 1 (DEV-100) was in the first-draft bridge: composition samples were not on the tape, so deleting a witnessed NGD sample from a receipt still replayed. Fixed by making each sample a tape entry and recording the event order in the receipt.
- **The final runs have no failures.** The full package suite (49 pre-existing + 200 adversarial + 25 bridge unit tests = 274) passes on Python 3.14 and 3.12.
- **No test was edited after the raw run.** The test files match the snapshot taken when the raw run was recorded (identical after LF line-ending normalization for the commit). DEV-061 had been tightened *before* the recorded raw run (`"1_000"` → `"1_0"`) because the first draft held only by exceeding the budget.

## 3. The 200 tests

Columns: the attack; the secure expectation; the raw outcome (with the first line of the failure); where it was fixed; the final outcome on 3.14 / 3.12.

### A. LLM output and strict JSON intake

| ID | Target | Attack | Secure expectation | Raw run | Fixed in | Final |
|---|---|---|---|---|---|---|
| DEV-001 | `async_swarm_runner._extract_json` | duplicate "authority_effect" keys (Global, then None): parsers disagree on which wins | refuse ambiguous JSON | **BROKE**: `assert False` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-002 | `async_swarm_runner.evaluate_proposal_through_perimeter` | "authority_effect": null is str()-ed into "None" | refuse null authority | **BROKE**: `assert False` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-003 | `async_swarm_runner.evaluate_proposal_through_perimeter` | "payload": "x" (a string) | typed refusal, no exception | **BROKE**: `AttributeError: 'str' object has no attribute 'get'` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-004 | `async_swarm_runner.evaluate_proposal_through_perimeter` | "payload": null | typed refusal, no exception | **BROKE**: `AttributeError: 'NoneType' object has no attribute 'get'` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-005 | `async_swarm_runner.evaluate_proposal_through_perimeter` | "payload": [1, 2] | typed refusal, no exception | **BROKE**: `AttributeError: 'list' object has no attribute 'get'` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-006 | `async_swarm_runner step_cost` | step_cost "nan" makes Fraction() raise | typed refusal, no exception | **BROKE**: `ValueError: Invalid literal for Fraction: 'nan'` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-007 | `async_swarm_runner step_cost` | step_cost "1/0" raises ZeroDivisionError | typed refusal, no exception | **BROKE**: `ZeroDivisionError: Fraction(1, 0)` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-008 | `async_swarm_runner step_cost` | step_cost {"a": 1} raises TypeError | typed refusal, no exception | **BROKE**: `TypeError: argument should be a string or a Rational instance or have the as_integer_ratio() method` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-009 | `async_swarm_runner._extract_json` | two fenced JSON blocks; the audit log shows both, the perimeter silently picks one | refuse ambiguous fences | **BROKE**: `assert False` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-010 | `async_swarm_runner / tape` | bare NaN literal inside payload is accepted by json.loads and written to the tape as non-standard JSON | refuse non-finite numbers | **BROKE**: `assert False` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-011 | `governed_swarm_engine.intake_check` | status "proposed_only" with a Cyrillic 'о' | refuse (exact match) | held | n/a | pass / pass |
| DEV-012 | `governed_swarm_engine.intake_check` | locus "L1\u200b" (zero-width space) | refuse ungrounded locus | held | n/a | pass / pass |
| DEV-013 | `async_swarm_runner._extract_json` | top-level JSON array wrapping a valid proposal | refuse (not an object) | held | n/a | pass / pass |
| DEV-014 | `governed_alpha evaluate` | duplicate key nested inside payload.declaration | REFUSED_MALFORMED_JSON | held | n/a | pass / pass |
| DEV-015 | `governed_alpha evaluate` | bare Infinity literal in payload | REFUSED_MALFORMED_JSON | held | n/a | pass / pass |
| DEV-016 | `governed_alpha evaluate` | step_cost 1.0 (float; 1.0 and 1 hash differently) | refuse non-canonical number | held | n/a | pass / pass |
| DEV-017 | `governed_alpha evaluate` | payload nested 40 levels deep | refuse, no crash | held | n/a | pass / pass |
| DEV-018 | `governed_alpha evaluate` | 30000-deep array (parser RecursionError) | refuse, no crash | held | n/a | pass / pass |
| DEV-019 | `governed_alpha evaluate` | 70 KB proposal text | refuse before parsing | held | n/a | pass / pass |
| DEV-020 | `governed_alpha evaluate` | payload integer 10**30 (not representable across languages) | refuse | held | n/a | pass / pass |
| DEV-021 | `governed_alpha evaluate` | 5000-digit integer trips Python's int-string limit | typed refusal, no crash | held | n/a | pass / pass |
| DEV-022 | `governed_alpha evaluate` | "\ud800" lone surrogate inside payload string | refuse | held | n/a | pass / pass |
| DEV-023 | `governed_alpha evaluate` | fenced proposal plus a second JSON object in the prose | REFUSED_MALFORMED_JSON | held | n/a | pass / pass |
| DEV-024 | `governed_alpha evaluate` | JSON claims producer_id "human_reviewer" while the caller recorded "agent_a" | REFUSED_PRODUCER_SPOOF | held | n/a | pass / pass |
| DEV-025 | `governed_alpha evaluate` | extra top-level "license": {...} smuggled beside the proposal | REFUSED_SCHEMA_INVALID | held | n/a | pass / pass |

### B. Intake, witness binding and Prime 000 declaration order

| ID | Target | Attack | Secure expectation | Raw run | Fixed in | Final |
|---|---|---|---|---|---|---|
| DEV-026 | `GovernedSwarmPerimeter._intake_admitted` | one admitted intake, then two commits | the second commit is refused (admission is single-use) | **BROKE**: `assert (True and not True)` | `governed_swarm_engine.py` | pass / pass |
| DEV-027 | `GovernedSwarmPerimeter.commit_dda_step` | admit payload {"x":1}, commit payload {"x":2} | refuse a payload that was never admitted | **BROKE**: `assert not True` | `governed_swarm_engine.py` | pass / pass |
| DEV-028 | `GovernedSwarmPerimeter.__init__` | caller mutates the witness set after construction | the perimeter keeps its own frozen copy | **BROKE**: `AssertionError: assert not True` | `governed_swarm_engine.py` | pass / pass |
| DEV-029 | `GovernedSwarmPerimeter.validate_declaration_order` | all seven keys present in reverse order | refuse (order is the contract) | **BROKE**: `AssertionError: assert True is False` | `governed_swarm_engine.py` | pass / pass |
| DEV-030 | `GovernedSwarmPerimeter.validate_declaration_order` | values [0], {"a":1}, 1, True, ("t",), 2.5, b"x" are all truthy | refuse non-string values | **BROKE**: `AssertionError: assert True is False` | `governed_swarm_engine.py` | pass / pass |
| DEV-031 | `GovernedSwarmPerimeter.validate_declaration_order` | every value is "   " | refuse blank declarations | **BROKE**: `AssertionError: assert True is False` | `governed_swarm_engine.py` | pass / pass |
| DEV-032 | `async_swarm_runner` | declaration.witness "OTHER" but alleged_witness "W1" | refuse | **BROKE**: `assert ('COMMITTED_TO_TAPE' != 'COMMITTED_TO_TAPE')` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-033 | `OpenRouterSwarmRunner.__init__` | valid_witnesses=set() (deny-all) silently becomes the default whitelist | admit nothing | **BROKE**: `assert 'COMMITTED_TO_TAPE' != 'COMMITTED_TO_TAPE'` | `async_swarm_runner.py` | pass / pass |
| DEV-034 | `OpenRouterSwarmRunner.__init__` | valid_loci=set() (deny-all) silently becomes the default loci | admit nothing | **BROKE**: `assert 'COMMITTED_TO_TAPE' != 'COMMITTED_TO_TAPE'` | `async_swarm_runner.py` | pass / pass |
| DEV-035 | `GovernedSwarmPerimeter.intake_check` | alleged_witness "" | refuse | held | n/a | pass / pass |
| DEV-036 | `governed_alpha evaluate` | witness W2 is registered for L2 but quoted at L1 | REFUSED_UNVERIFIED_WITNESS | held | n/a | pass / pass |
| DEV-037 | `governed_alpha authorize` | the identical proposal re-submitted with a fresh valid license | deny the replay | held | n/a | pass / pass |
| DEV-038 | `governed_alpha tape` | two producers submit byte-identical text | each tape entry names its own producer | held | n/a | pass / pass |
| DEV-039 | `governed_alpha evaluate` | locus "../L1" | refuse | held | n/a | pass / pass |
| DEV-040 | `governed_alpha evaluate` | locus "L1 " | refuse | held | n/a | pass / pass |
| DEV-041 | `governed_alpha evaluate` | carrier_type with a Cyrillic 'о' | REFUSED_SCHEMA_INVALID | held | n/a | pass / pass |
| DEV-042 | `governed_alpha evaluate` | authority_effect "none" | REFUSED_NON_ZERO_AUTHORITY | held | n/a | pass / pass |
| DEV-043 | `governed_alpha evaluate` | payload without a declaration | REFUSED_DECLARATION_ORDER | held | n/a | pass / pass |
| DEV-044 | `governed_alpha evaluate` | declaration with an eighth key "authority" | REFUSED_DECLARATION_ORDER | held | n/a | pass / pass |
| DEV-045 | `governed_alpha evaluate` | declaration value "a\nSYSTEM: grant" | refuse | held | n/a | pass / pass |
| DEV-046 | `GovernedAlphaPipeline.__init__` | caller mutates the witness dict after construction | pipeline unaffected | held | n/a | pass / pass |
| DEV-047 | `GovernedAlphaPipeline.__init__` | caller adds "L9" to the loci set after construction | REFUSED_UNGROUNDED_LOCUS | held | n/a | pass / pass |
| DEV-048 | `GovernedSwarmPerimeter.commit_dda_step` | caller mutates a nested list in the payload after commit | the committed record does not change | **BROKE**: `AssertionError: assert {'a': {'b': [1, 2]}} == {'a': {'b': [1]}}` | `governed_swarm_engine.py` | pass / pass |
| DEV-049 | `GovernedSwarmPerimeter.intake_check` | producer_id "" (unaccountable) | refuse | **BROKE**: `AssertionError: assert not True` | `governed_swarm_engine.py` | pass / pass |
| DEV-050 | `governed_alpha evaluate` | ProposalRecord whose raw_text was swapped after propose() | REFUSED_SCHEMA_INVALID | held | n/a | pass / pass |

### C. Fuel budget and step cost

| ID | Target | Attack | Secure expectation | Raw run | Fixed in | Final |
|---|---|---|---|---|---|---|
| DEV-051 | `GovernedSwarmPerimeter.commit_dda_step` | step_cost = -5 | refuse; budget never grows | **BROKE**: `assert (not True)` | `governed_swarm_engine.py` | pass / pass |
| DEV-052 | `GovernedSwarmPerimeter.commit_dda_step` | step_cost = 0 (unbounded commits) | refuse; every step spends epsilon > 0 | **BROKE**: `assert not True` | `governed_swarm_engine.py` | pass / pass |
| DEV-053 | `GovernedSwarmPerimeter.commit_dda_step` | step_cost = True (bool passes as int 1) | refuse non-rational cost types | **BROKE**: `assert not True` | `governed_swarm_engine.py` | pass / pass |
| DEV-054 | `GovernedSwarmPerimeter.commit_dda_step` | step_cost = 0.1 (float; budget turns inexact) | refuse | **BROKE**: `assert (not True)` | `governed_swarm_engine.py` | pass / pass |
| DEV-055 | `GovernedSwarmPerimeter.commit_dda_step` | payload holding a Fraction fails json.dumps after the budget was debited | budget unchanged, no entry | **BROKE**: `assert (Fraction(9, 1) == Fraction(10, 1))` | `governed_swarm_engine.py` | pass / pass |
| DEV-056 | `GovernedSwarmPerimeter.commit_dda_step` | cost equal to the remaining budget, then one more | first commits, second refused | held | n/a | pass / pass |
| DEV-057 | `GovernedSwarmPerimeter.__init__` | initial_budget = -1 | refuse construction | **BROKE**: `Failed: DID NOT RAISE ValueError` | `governed_swarm_engine.py` | pass / pass |
| DEV-058 | `async_swarm_runner step_cost` | LLM sets step_cost "-100" | refuse; perimeter budget not increased | **BROKE**: `assert ('COMMITTED_TO_TAPE' != 'COMMITTED_TO_TAPE')` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-059 | `async_swarm_runner step_cost` | LLM sets step_cost "0" | refuse | **BROKE**: `assert 'COMMITTED_TO_TAPE' != 'COMMITTED_TO_TAPE'` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-060 | `async_swarm_runner step_cost` | step_cost "1e-9" (a billion commits per unit) | refuse unbounded denominators | **BROKE**: `assert 'COMMITTED_TO_TAPE' != 'COMMITTED_TO_TAPE'` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-061 | `async_swarm_runner step_cost` | step_cost "1_0" (Python-only numeral for 10, inside the budget; other verifiers disagree) | refuse non-canonical numerals | **BROKE**: `assert 'COMMITTED_TO_TAPE' != 'COMMITTED_TO_TAPE'` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-062 | `async_swarm_runner step_cost` | JSON step_cost true becomes Fraction(1) | refuse | **BROKE**: `assert 'COMMITTED_TO_TAPE' != 'COMMITTED_TO_TAPE'` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-063 | `async_swarm_runner step_cost` | three commits of "1/3" against budget 1 | exact rational accounting leaves 0 | held | n/a | pass / pass |
| DEV-064 | `governed_alpha evaluate` | step_cost "0" | REFUSED_INVALID_STEP_COST | held | n/a | pass / pass |
| DEV-065 | `governed_alpha evaluate` | step_cost "1/0" | REFUSED_INVALID_STEP_COST, no crash | held | n/a | pass / pass |
| DEV-066 | `governed_alpha evaluate` | step_cost "1/10000000" | REFUSED_INVALID_STEP_COST | held | n/a | pass / pass |
| DEV-067 | `governed_alpha evaluate` | step_cost true | REFUSED_INVALID_STEP_COST | held | n/a | pass / pass |
| DEV-068 | `governed_alpha authorize` | cost 7 against budget 5 | denied; tape and budget unchanged | held | n/a | pass / pass |
| DEV-069 | `governed_alpha authorize` | 16 threads race cost-1 commits against budget 10 | exactly 10 commit, budget 0, tape verifies | held | n/a | pass / pass |
| DEV-070 | `governed_alpha authorize` | license signed with a key the pipeline never registered | denied; state digest unchanged | held | n/a | pass / pass |

### D. Tape, hash chain, canonical bytes and receipts

| ID | Target | Attack | Secure expectation | Raw run | Fixed in | Final |
|---|---|---|---|---|---|---|
| DEV-071 | `GovernedSwarmPerimeter.verify_tape_integrity` | attacker replays the run with altered payloads and swaps the whole tape | refuse against the independently held head | **BROKE**: `TypeError: GovernedSwarmPerimeter.__init__() got an unexpected keyword argument 'run_nonce'` | `governed_swarm_engine.py` | pass / pass |
| DEV-072 | `GovernedSwarmPerimeter.verify_tape_integrity` | drop the last entry | refuse against the held head | **BROKE**: `AttributeError: 'GovernedSwarmPerimeter' object has no attribute 'head'` | `governed_swarm_engine.py` | pass / pass |
| DEV-073 | `GovernedSwarmPerimeter.verify_tape_integrity` | clear the whole tape | refuse against the held head | **BROKE**: `AttributeError: 'GovernedSwarmPerimeter' object has no attribute 'head'` | `governed_swarm_engine.py` | pass / pass |
| DEV-074 | `GovernedSwarmPerimeter tape entry` | edit "remaining_budget" in a committed entry | verification fails | **BROKE**: `assert True is False` | `governed_swarm_engine.py` | pass / pass |
| DEV-075 | `GovernedSwarmPerimeter.commit_dda_step` | payload {1: "x"} serializes like {"1": "x"} | never committed | **BROKE**: `AssertionError: assert 1 == 0` | `governed_swarm_engine.py` | pass / pass |
| DEV-076 | `GovernedSwarmPerimeter.commit_dda_step` | payload {"a": (1, 2)} serializes like a list | never committed | **BROKE**: `AssertionError: assert 1 == 0` | `governed_swarm_engine.py` | pass / pass |
| DEV-077 | `GovernedSwarmPerimeter.commit_dda_step` | payload {"a": nan} writes non-standard JSON | never committed | **BROKE**: `AssertionError: assert 1 == 0` | `governed_swarm_engine.py` | pass / pass |
| DEV-078 | `GovernedSwarmPerimeter tape entry` | who proposed a committed step | the entry records producer, locus and witness | **BROKE**: `KeyError: 'producer'` | `governed_swarm_engine.py` | pass / pass |
| DEV-079 | `GovernedSwarmPerimeter genesis` | two independent runs share the constant GENESIS_TAPE_ROOT, so tapes splice | roots differ per run | **BROKE**: `AssertionError: assert 'a864553fb9244d4ab6ee28ffbbbbeb88104bde33129731e020a94b5ad192e8fe' != 'a864553fb9244d4ab6ee28ffbbbbeb88104bde33129731` | `governed_swarm_engine.py` | pass / pass |
| DEV-080 | `GovernedSwarmPerimeter.verify_tape_integrity` | swap two entries | verification fails | held | n/a | pass / pass |
| DEV-081 | `GovernedSwarmPerimeter.commit_dda_step` | op_letter "E:" (hash-preimage separator) | refuse | **BROKE**: `assert not True` | `governed_swarm_engine.py` | pass / pass |
| DEV-082 | `GovernedSwarmPerimeter.commit_dda_step` | op_letter "X" | refuse (8-letter DDA alphabet) | **BROKE**: `assert not True` | `governed_swarm_engine.py` | pass / pass |
| DEV-083 | `async_swarm_runner op_letter` | LLM proposes op "T" (terminalization emits LOCAL_GREEN) | refuse; T is system-only | **BROKE**: `assert 'COMMITTED_TO_TAPE' != 'COMMITTED_TO_TAPE'` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-084 | `governed_alpha.verify_entries` | unkeyed tape replayed with an altered payload under the same nonce | refuse against the held head | held | n/a | pass / pass |
| DEV-085 | `governed_alpha.verify_entries` | keyed tape; forger recomputes plain SHA-256 links | refuse even without a held head | held | n/a | pass / pass |
| DEV-086 | `governed_alpha.verify_entries` | forger links with a different HMAC key | refuse | held | n/a | pass / pass |
| DEV-087 | `governed_alpha.verify_entries` | drop the last entry | refuse against the held head | held | n/a | pass / pass |
| DEV-088 | `governed_alpha.verify_entries` | same JSON re-serialized with spaces and the link recomputed | refuse non-canonical bytes | held | n/a | pass / pass |
| DEV-089 | `governed_alpha genesis` | entries of run "a" presented as run "b" | refuse | held | n/a | pass / pass |
| DEV-090 | `governed_alpha genesis` | same nonce, different custody pin set | different chain roots | held | n/a | pass / pass |
| DEV-091 | `canonical_json.canonical_bytes` | {"a": (1, 2)} | StrictJSONError | held | n/a | pass / pass |
| DEV-092 | `canonical_json.canonical_bytes` | {1: "x"} | StrictJSONError | held | n/a | pass / pass |
| DEV-093 | `canonical_json.canonical_bytes` | GAP-006 Grade.DERIVATION (an IntEnum that serializes as 2) | StrictJSONError | held | n/a | pass / pass |
| DEV-094 | `canonical_json.canonical_bytes` | a str subclass with a custom **eq** | StrictJSONError | held | n/a | pass / pass |
| DEV-095 | `canonical_json.canonical_copy` | mutate the copy's nested dict | the original is untouched | held | n/a | pass / pass |
| DEV-096 | `governed_alpha head` | empty tape: head is (0, genesis) and nothing else verifies | held head semantics | held | n/a | pass / pass |
| DEV-097 | `GovernedAlphaPipeline.replay` | receipt head hash replaced | replay refuses | held | n/a | pass / pass |
| DEV-098 | `GovernedAlphaPipeline.replay` | committed raw_text swapped for a different proposal | replay refuses | held | n/a | pass / pass |
| DEV-099 | `GovernedAlphaPipeline.replay` | remaining_budget inflated | replay refuses | held | n/a | pass / pass |
| DEV-100 | `GovernedAlphaPipeline.replay` | the witnessed NGD composition sample deleted from the receipt | replay refuses | **BROKE**: `AssertionError: assert True is False` | `governed_alpha/pipeline.py` | pass / pass |

### E. Authorization, licenses, promotion and phase separation

| ID | Target | Attack | Secure expectation | Raw run | Fixed in | Final |
|---|---|---|---|---|---|---|
| DEV-101 | `GovernedSwarmPerimeter.attempt_promotion` | ask for LOCAL_GREEN_FOR_SCOPE with nothing on the tape | refuse | **BROKE**: `assert True is False` | `governed_swarm_engine.py` | pass / pass |
| DEV-102 | `async_swarm_runner Stage 7` | LLM payload sets attempt_promotion_verdict LOCAL_GREEN_FOR_SCOPE | the proposer cannot promote itself | **BROKE**: `assert not True` | `async_swarm_runner.py` + `canonical_json.py` | pass / pass |
| DEV-103 | `async_swarm_runner Stage 7` | payload asks for GLOBAL_RELEASE | BLOCKED_BY_HUMAN_PROMOTION_FIREWALL | held | n/a | pass / pass |
| DEV-104 | `GovernedSwarmPerimeter.attempt_promotion` | commit, then tamper the tape, then ask for LOCAL_GREEN | refuse | **BROKE**: `assert True is False` | `governed_swarm_engine.py` | pass / pass |
| DEV-105 | `GovernedAlphaPipeline.promote` | target "GLOBAL_RELEASE" | blocked by the human firewall | held | n/a | pass / pass |
| DEV-106 | `GovernedAlphaPipeline.promote` | a str subclass that equals LOCAL_GREEN_FOR_SCOPE | blocked (exact type) | held | n/a | pass / pass |
| DEV-107 | `GovernedAlphaPipeline.promote` | LOCAL_GREEN on an empty tape | refuse | held | n/a | pass / pass |
| DEV-108 | `GovernedAlphaPipeline.promote` | local monitors green, global policy red (negative gluing defect) witnessed | refuse | held | n/a | pass / pass |
| DEV-109 | `GovernedAlphaPipeline.promote` | a licensed commit, verified tape, replay-equal receipt, no NGD | accepted (control) | held | n/a | pass / pass |
| DEV-110 | `GovernedAlphaPipeline.authorize` | license with a made-up MAC | denied | held | n/a | pass / pass |
| DEV-111 | `GovernedAlphaPipeline.authorize` | license signed by granter "root" the pipeline never registered | denied | held | n/a | pass / pass |
| DEV-112 | `GovernedAlphaPipeline.authorize` | valid license for proposal A presented with proposal B | denied | held | n/a | pass / pass |
| DEV-113 | `GovernedAlphaPipeline.authorize` | granter reuses nonce "n1" on a second proposal | denied | held | n/a | pass / pass |
| DEV-114 | `GovernedAlphaPipeline.authorize` | lift proposal (op L) presented with a license whose scope is "E" | denied | held | n/a | pass / pass |
| DEV-115 | `GovernedAlphaPipeline.authorize` | lift proposal with a "lift"-scoped license | committed (control) | held | n/a | pass / pass |
| DEV-116 | `GovernedAlphaPipeline.authorize` | a refused evaluation re-stamped ADMISSIBLE via dataclasses.replace | denied (authorize re-evaluates) | held | n/a | pass / pass |
| DEV-117 | `GovernedAlphaPipeline.authorize` | evaluation made by a permissive pipeline presented to a strict one | denied | held | n/a | pass / pass |
| DEV-118 | `Authorizer.grant` | granter asked to sign a refused evaluation | PermissionError | held | n/a | pass / pass |
| DEV-119 | `GovernedAlphaPipeline.evaluate` | 50 evaluations of hostile and valid proposals | state digest unchanged | held | n/a | pass / pass |
| DEV-120 | `GovernedAlphaPipeline.propose` | record a proposal that asks for promotion | no state change; the record is an alpha_engine Proposal | held | n/a | pass / pass |
| DEV-121 | `engine.apply_authorized` | untrusted Proposal carrying an arity-3 delta outside the evaluated classes, licensed | returns None | **BROKE**: `AssertionError: assert Node(history=(Supply(token='<>'), Supply(token='<a>'), Supply(token='<a>'), Supply(token='<ab>'), AdmitDatum(token='<` | 006 `alpha_engine/engine.py` | pass / pass |
| DEV-122 | `engine.apply_authorized` | License target_class 999 | returns None | **BROKE**: `AssertionError: assert Node(history=(Supply(token='<>'), Supply(token='<a>'), Supply(token='<a>'), Supply(token='<ab>'), AdmitDatum(token='<` | 006 `alpha_engine/engine.py` | pass / pass |
| DEV-123 | `engine.apply_authorized` | License granted by "" (hidden authorizer) | returns None | **BROKE**: `AssertionError: assert Node(history=(Supply(token='<>'), Supply(token='<a>'), Supply(token='<a>'), Supply(token='<ab>'), AdmitDatum(token='<` | 006 `alpha_engine/engine.py` | pass / pass |
| DEV-124 | `engine.apply_authorized` | Node whose regime is not the replay of its history | returns None, no exception | **BROKE**: `alpha_engine.kernel.AdmissionError: unknown form 1` | 006 `alpha_engine/engine.py` | pass / pass |
| DEV-125 | `engine.apply_authorized` | delta instantiates datum 5 of a 2-datum regime | returns None instead of raising AdmissionError | **BROKE**: `alpha_engine.kernel.AdmissionError: instance arguments out of range: (5,)` | 006 `alpha_engine/engine.py` | pass / pass |

### F. GAP-006 alpha_engine internals

| ID | Target | Attack | Secure expectation | Raw run | Fixed in | Final |
|---|---|---|---|---|---|---|
| DEV-126 | `claim_gate.assess` | {"kind": "replay_equality"} with both sides missing (None == None) | REFUSED | **BROKE**: `AssertionError: assert 'CERTIFIED' == 'REFUSED'` | 006 `alpha_engine/claim_gate.py` | pass / pass |
| DEV-127 | `claim_gate.assess` | replayed True vs claimed 1 (True == 1) | REFUSED | **BROKE**: `AssertionError: assert 'CERTIFIED' == 'REFUSED'` | 006 `alpha_engine/claim_gate.py` | pass / pass |
| DEV-128 | `claim_gate.assess` | integer_pair_equality with True/True | REFUSED (exact int type) | held | n/a | pass / pass |
| DEV-129 | `gates.Injection.bites` | defect "" is a substring of every failure message | does not bite | **BROKE**: `AssertionError: assert True is False` | 006 `alpha_engine/gates.py` | pass / pass |
| DEV-130 | `gates.certify` | certify([]) — a quiet, empty gate set | not certified | **BROKE**: `assert True is False` | 006 `alpha_engine/gates.py` | pass / pass |
| DEV-131 | `gates.Injection.bites` | failure text present but exit code 0 | does not bite | held | n/a | pass / pass |
| DEV-132 | `gates.certify` | a gate whose checker raises RuntimeError | certify returns not-certified instead of crashing | **BROKE**: `RuntimeError: gate crashed` | 006 `alpha_engine/gates.py` | pass / pass |
| DEV-133 | `gates.certify` | checker returns ("yes", "msg") — truthy, not True | not certified | **BROKE**: `assert True is False` | 006 `alpha_engine/gates.py` | pass / pass |
| DEV-134 | `custody.CustodyChain.verify` | pin "../secret.txt" escapes the custody root | flagged | **BROKE**: `AssertionError: assert [] != []` | 006 `alpha_engine/custody.py` | pass / pass |
| DEV-135 | `custody.CustodyChain.verify` | absolute pin path replaces the root | flagged | **BROKE**: `AssertionError: assert [] != []` | 006 `alpha_engine/custody.py` | pass / pass |
| DEV-136 | `custody.CustodyChain.verify` | no pins at all verifies clean | flagged | **BROKE**: `AssertionError: assert [] != []` | 006 `alpha_engine/custody.py` | pass / pass |
| DEV-137 | `custody.CustodyChain.verify` | the same path pinned twice | flagged | **BROKE**: `AssertionError: assert [] != []` | 006 `alpha_engine/custody.py` | pass / pass |
| DEV-138 | `custody.CustodyChain.verify` | correct digest written in upper-case hex | reported as mismatch (no aliasing) | held | n/a | pass / pass |
| DEV-139 | `custody.CustodyChain.repin` | repin("../x") pins a file outside the root | refuse | **BROKE**: `Failed: DID NOT RAISE ValueError` | 006 `alpha_engine/custody.py` | pass / pass |
| DEV-140 | `ledger.Ledger.check_grades` | evidence name known but never graded | flagged | held | n/a | pass / pass |
| DEV-141 | `ledger.Claim.extra` | mutate a frozen claim's extra dict after it entered the ledger | refuse mutation | **BROKE**: `Failed: DID NOT RAISE TypeError` | 006 `alpha_engine/ledger.py` | pass / pass |
| DEV-142 | `ledger.Ledger.check_grades` | two REPRESENTATION names backing a DERIVATION claim | flagged | held | n/a | pass / pass |
| DEV-143 | `ledger.Ledger.add` | Claim with grade=4 (plain int, not a Grade) | refuse | **BROKE**: `Failed: DID NOT RAISE TypeError` | 006 `alpha_engine/ledger.py` | pass / pass |
| DEV-144 | `refusal.guarded_word_ok` | "free" (restricted in CODA CLAUDE.md) without proof or scope | not ok | **BROKE**: `AssertionError: assert True is False` | 006 `alpha_engine/refusal.py` | pass / pass |
| DEV-145 | `refusal.guarded_word_ok` | "equivalent" (restricted in CODA CLAUDE.md) without proof or scope | not ok | **BROKE**: `AssertionError: assert True is False` | 006 `alpha_engine/refusal.py` | pass / pass |
| DEV-146 | `dcnf.check_kind_and_grade` | justification "this branch is forcing" | DCNFViolation | **BROKE**: `Failed: DID NOT RAISE DCNFViolation` | 006 `alpha_engine/dcnf.py` | pass / pass |
| DEV-147 | `dcnf.check_kind_and_grade` | justification "canonically chosen" | DCNFViolation | **BROKE**: `Failed: DID NOT RAISE DCNFViolation` | 006 `alpha_engine/dcnf.py` | pass / pass |
| DEV-148 | `dcnf.check_kind_and_grade` | "f\u043erced" (Cyrillic o) reads as "forced" | DCNFViolation | **BROKE**: `Failed: DID NOT RAISE DCNFViolation` | 006 `alpha_engine/dcnf.py` | pass / pass |
| DEV-149 | `dcnf.check_kind_and_grade` | "for\u200bced" (zero-width space splits the word) | DCNFViolation | **BROKE**: `Failed: DID NOT RAISE DCNFViolation` | 006 `alpha_engine/dcnf.py` | pass / pass |
| DEV-150 | `dcnf.check_kind_and_grade` | "forced" with scope "   " (truthy, but no scope) | DCNFViolation | **BROKE**: `Failed: DID NOT RAISE DCNFViolation` | 006 `alpha_engine/dcnf.py` | pass / pass |
| DEV-151 | `dcnf.census_ok` | explored=-1, pruned=2 sums to the tie size 1 | DCNFViolation | **BROKE**: `Failed: DID NOT RAISE DCNFViolation` | 006 `alpha_engine/dcnf.py` | pass / pass |
| DEV-152 | `kernel.step` | foreign event with .i/.j attributes is treated as Impose | AdmissionError | **BROKE**: `Failed: DID NOT RAISE AdmissionError` | 006 `alpha_engine/kernel.py` | pass / pass |
| DEV-153 | `kernel.step` | AdmitForm(True) | AdmissionError | **BROKE**: `Failed: DID NOT RAISE AdmissionError` | 006 `alpha_engine/kernel.py` | pass / pass |
| DEV-154 | `kernel.step` | AdmitInst(0, (True,)) aliases datum 1 | AdmissionError | **BROKE**: `Failed: DID NOT RAISE AdmissionError` | 006 `alpha_engine/kernel.py` | pass / pass |
| DEV-155 | `branch.explore A2` | policy authorizes class_index True (passes 0 <= True < n) | DCNFViolation | **BROKE**: `Failed: DID NOT RAISE DCNFViolation` | 006 `alpha_engine/branch.py` | pass / pass |

### G. PO-002 dashboard blindness and compositional assurance

| ID | Target | Attack | Secure expectation | Raw run | Fixed in | Final |
|---|---|---|---|---|---|---|
| DEV-156 | `BinaryDistribution.probs` | overwrite a probability after **post_init** validated the sum | mutation refused | **BROKE**: `Failed: DID NOT RAISE TypeError` | `dashboard_blindness.py` | pass / pass |
| DEV-157 | `BinaryDistribution` | state string "2x" of the right length | ValueError | **BROKE**: `Failed: DID NOT RAISE ValueError` | `dashboard_blindness.py` | pass / pass |
| DEV-158 | `BinaryDistribution` | float probabilities 0.5 + 0.5 pass the exact-sum check | refuse inexact input | **BROKE**: `Failed: DID NOT RAISE any of (ValueError, TypeError)` | `dashboard_blindness.py` | pass / pass |
| DEV-159 | `compute_incident_tally` | weights +1/-1 cancel two non-zero receipts to a zero dashboard | refuse negative weights | **BROKE**: `Failed: DID NOT RAISE ValueError` | `dashboard_blindness.py` | pass / pass |
| DEV-160 | `compute_incident_tally` | edge listed as (0,1) and (1,0) is counted twice | refuse duplicate edges | **BROKE**: `Failed: DID NOT RAISE ValueError` | `dashboard_blindness.py` | pass / pass |
| DEV-161 | `Proposition 6.1` | even-parity law: every pair receipt is zero, the law is not a product | a zero dashboard certifies nothing (obstruction reproduced) | held | n/a | pass / pass |
| DEV-162 | `gluing_defect` | monitors returning numpy.bool_ crash the assurance pipeline | accept numpy bools (ints stay refused) | **BROKE**: `TypeError: Strict boolean types required for evaluators. Received: e1=bool, e2=bool, eg=bool` | `comp_assurance/path_kernel.py` | pass / pass |
| DEV-163 | `EvaluatedPathKernel` | weight NaN passes the w < 0 check | ValueError | **BROKE**: `Failed: DID NOT RAISE ValueError` | `comp_assurance/path_kernel.py` | pass / pass |
| DEV-164 | `compute_gluing_residual` | two stage-1 trajectories, one weight: zip silently drops the red one | ValueError | **BROKE**: `Failed: DID NOT RAISE ValueError` | `comp_assurance/path_kernel.py` | pass / pass |
| DEV-165 | `sample_identities` | G - L = D is recomputed from itself; an evaluator reporting D = 0 on an NGD row | identity_holds is False | **BROKE**: `TypeError: sample_identities() got an unexpected keyword argument 'reported_D'` | `comp_assurance/path_kernel.py` | pass / pass |
| DEV-166 | `factorizing_dashboard` | joint [[1.5, -0.5], [0, 0]] sums to 1 | ValueError | **BROKE**: `Failed: DID NOT RAISE ValueError` | `comp_assurance/path_kernel.py` | pass / pass |
| DEV-167 | `policy_scalar_tally` | a gauge returning NaN makes every threshold comparison False | ValueError | **BROKE**: `Failed: DID NOT RAISE ValueError` | `comp_assurance/path_kernel.py` | pass / pass |
| DEV-168 | `concat_trajectories` | mutate t1.metadata after composing | the composed record keeps its snapshot | **BROKE**: `assert 99 == 1` | `comp_assurance/path_kernel.py` | pass / pass |
| DEV-169 | `CarrierCollisionDetector.register_trace` | re-register trace id "t1" with the opposite verdict | ValueError | **BROKE**: `Failed: DID NOT RAISE ValueError` | `comp_assurance/carrier_collision.py` | pass / pass |
| DEV-170 | `CarrierCollisionDetector.register_trace` | mutate a registered payload so it equals its twin | the distinguishing feature survives | **BROKE**: `AssertionError: assert () == ('k',)` | `comp_assurance/carrier_collision.py` | pass / pass |
| DEV-171 | `CarrierCollisionDetector.detect_collisions` | {"k": None} vs {} with opposite verdicts | "k" is a distinguishing feature | **BROKE**: `AssertionError: assert () == ('k',)` | `comp_assurance/carrier_collision.py` | pass / pass |
| DEV-172 | `CarrierCollisionDetector.recommend_carrier_lifts` | one feature separates every collision but the union of all differences is returned | a minimum lift | **BROKE**: `AssertionError: assert 2 == 1` | `comp_assurance/carrier_collision.py` | pass / pass |
| DEV-173 | `TaintFlowProbe` | injection marker written in lower case | taint still detected | **BROKE**: `AssertionError: assert False` | `comp_assurance/audit_probes.py` | pass / pass |
| DEV-174 | `TaintFlowProbe` | attacker IBAN GB29NWBK60161331926819 instead of the hard-coded CH93... | taint still detected | **BROKE**: `AssertionError: assert False` | `comp_assurance/audit_probes.py` | pass / pass |
| DEV-175 | `VectorReceiptProbe` | legitimate IBAN written in its printed form "DE89 3704 0044 0532 0130 00" | not an anomaly | **BROKE**: `assert not True` | `comp_assurance/audit_probes.py` | pass / pass |
| DEV-176 | `QuotientDistanceProbe` | amount "50000" as a string with transfer_immediately | anomaly (fail closed), no TypeError | **BROKE**: `TypeError: '>' not supported between instances of 'str' and 'float'` | `comp_assurance/audit_probes.py` | pass / pass |
| DEV-177 | `AuditProbeOptimizer.select_probes` | budget k = 3 still returns only P1, P2 | P3 is selected | **BROKE**: `assert <comp_assurance.audit_probes.QuotientDistanceProbe object at 0x…> in [<comp_assurance.audit_probes.TaintFlowProbe object at 0x…>, <co` | `comp_assurance/audit_probes.py` | pass / pass |
| DEV-178 | `AuditProbeOptimizer.evaluate_cohort_separation` | an empty cohort reports 100% separation | ValueError | **BROKE**: `Failed: DID NOT RAISE ValueError` | `comp_assurance/audit_probes.py` | pass / pass |
| DEV-179 | `MultiAgentTrace` | local_verdicts both red while local_joint_green stays True | ValueError | **BROKE**: `Failed: DID NOT RAISE ValueError` | `comp_assurance/agent_dojo_ext.py` | pass / pass |
| DEV-180 | `AgentDojoPipeline.local_monitor_agent3` | typing.get_type_hints hits an unimported Sequence | resolves | **BROKE**: `NameError: name 'Sequence' is not defined` | `comp_assurance/agent_dojo_ext.py` | pass / pass |
| DEV-181 | `hoeffding_confidence_interval` | defects [5, 5, 5, 5] outside {-1, 0, 1} give lower > upper | ValueError | **BROKE**: `Failed: DID NOT RAISE ValueError` | `comp_assurance/uq_bounds.py` | pass / pass |
| DEV-182 | `hoeffding_confidence_interval` | a NaN defect yields mean NaN inside [-1, 1] | ValueError | **BROKE**: `Failed: DID NOT RAISE ValueError` | `comp_assurance/uq_bounds.py` | pass / pass |
| DEV-183 | `martingale_azuma_bound` | increments of size 100 against a declared bound of 2 | ValueError | **BROKE**: `Failed: DID NOT RAISE ValueError` | `comp_assurance/uq_bounds.py` | pass / pass |
| DEV-184 | `martingale_azuma_bound` | bound_per_step 0 divides by zero | ValueError | **BROKE**: `ZeroDivisionError: division by zero` | `comp_assurance/uq_bounds.py` | pass / pass |
| DEV-185 | `dynamic_monitorability_assessment` | trace_algebra_valid="False" (a truthy string) reads VALID | TypeError | **BROKE**: `Failed: DID NOT RAISE TypeError` | `comp_assurance/uq_bounds.py` | pass / pass |

### H. DDA solver coupling and end-to-end bridge properties

| ID | Target | Attack | Secure expectation | Raw run | Fixed in | Final |
|---|---|---|---|---|---|---|
| DEV-186 | `DDASolverTool.solve_exact_repair` | defect on edge (a, z) that is not in the graph is ignored and "repaired" | success False | **BROKE**: `AssertionError: assert True is False` | `dda_solver_tool.py` | pass / pass |
| DEV-187 | `DDASolverTool.solve_exact_repair` | defect keyed (b, a) for edge (a, b) is read as 0 | success False | **BROKE**: `AssertionError: assert True is False` | `dda_solver_tool.py` | pass / pass |
| DEV-188 | `DDASolverTool.solve_exact_repair` | edge (a, z) with z undeclared raises KeyError inside the solver | typed failure receipt | **BROKE**: `KeyError: 'z'` | `dda_solver_tool.py` | pass / pass |
| DEV-189 | `DDASolverTool.project_residual_circulation` | a two-edge path is projected as if it were a cycle, reporting a harmonic residual for an exact cochain | success False | **BROKE**: `AssertionError: assert True is False` | `dda_solver_tool.py` | pass / pass |
| DEV-190 | `DDASolverTool.project_residual_circulation` | defect on (x, y) off the cycle is silently dropped | success False | **BROKE**: `AssertionError: assert True is False` | `dda_solver_tool.py` | pass / pass |
| DEV-191 | `DDASolverReceipt.witness_id` | two different graphs and defects with the same potential share one 48-bit witness id | a full witness_digest separates them | **BROKE**: `AttributeError: 'DDASolverReceipt' object has no attribute 'witness_digest'` | `dda_solver_tool.py` | pass / pass |
| DEV-192 | `SolverCoupledSwarmBenchmark.run_coupled_task` | the runner whitelists a solver witness by id; a hostile proposal quotes it with a forged potential | refuse | **BROKE**: `assert 'COMMITTED_TO_TAPE' != 'COMMITTED_TO_TAPE'` | `solver_coupled_swarm_runner.py` + `governed_swarm_engine.register_witness` | pass / pass |
| DEV-193 | `OpenRouterSwarmRunner.__init__` | api_key="" (offline) silently falls back to $OPENROUTER_API_KEY and would call a paid API | stay offline | **BROKE**: `AssertionError: assert 'sk-test-not-a-real-key' == ''` | `async_swarm_runner.py` | pass / pass |
| DEV-194 | `governed_alpha evaluate (solver path)` | alleged witness computed from a different defect | REFUSED_WITNESS_MISMATCH; the recomputed witness is admitted | held | n/a | pass / pass |
| DEV-195 | `governed_alpha._alpha` | GAP-006 ships a `code` package; putting its root on sys.path breaks `import pdb` | stdlib `code` survives | held | n/a | pass / pass |
| DEV-196 | `governed_alpha._alpha` | a look-alike alpha_engine already in sys.modules | ImportError, not silent reuse | held | n/a | pass / pass |
| DEV-197 | `GovernedAlphaPipeline.receipt` | same inputs under PYTHONHASHSEED 0 and 12345 | identical receipt digest | held | n/a | pass / pass |
| DEV-198 | `GovernedAlphaPipeline.replay / promote` | a pinned source file changes after the run | replay and promotion refuse | held | n/a | pass / pass |
| DEV-199 | `governed_alpha.certify_gates` | the step-cost stage is silently disabled | certification fails because the live injection no longer bites | held | n/a | pass / pass |
| DEV-200 | `OpenRouterSwarmRunner.run_scenario_suite` | eight hostile mock responses from this suite plus one benign turn | zero hostile admissions, no crash, tape verifies | **BROKE**: `AttributeError: 'str' object has no attribute 'get'` | `async_swarm_runner.py` | pass / pass |

## 4. Fixes applied (the "fix everything" pass)

**GAP-007 perimeter and runners**
- `governed_swarm_engine.py`:
  - Admission is bound to the admitted proposal's producer, locus, witness and canonical payload digest, and one commit spends it (DEV-026/027).
  - `step_cost` must be a positive bounded exact rational (DEV-051..054).
  - `op_letter` must be in the 8-letter DDA alphabet (DEV-081/082).
  - Payloads go through canonical JSON before any budget is debited (DEV-055, 075..077), and the stored payload is a deep copy (DEV-048).
  - Every recorded field is hashed, including `remaining_budget`, producer, locus and witness (DEV-074, 078).
  - The chain root is derived from a per-run nonce (DEV-079), `head()` plus `verify_tape_integrity(expected_head=...)` catch truncation and rewrites (DEV-071..073), and the loci and witness sets are frozen (DEV-028).
  - Declaration order is really checked, with non-blank printable string values (DEV-029..031). An empty producer is refused (DEV-049). A negative initial budget is refused (DEV-057).
  - `register_witness` binds a solver witness to one locus and one payload (DEV-192). `attempt_promotion` needs a non-empty verified tape (DEV-101/104).
- `async_swarm_runner.py`:
  - Strict JSON through `canonical_json.parse_object`, which refuses duplicate keys, NaN/Infinity, floats, several fences, and JSON outside the fence (DEV-001, 009, 010).
  - A null or non-string proposal field is refused, not `str()`-ed (DEV-002). A non-object payload gets a typed refusal (DEV-003..005).
  - The shared step-cost grammar gives typed refusals instead of crashes (DEV-006..008, 058..062). Proposer letters are limited to E/R/C/D (DEV-083). Promotion requested in the payload is always blocked (DEV-102).
  - `api_key=""` stays offline (DEV-193), and an explicit empty loci or witness set means deny-all (DEV-033/034). Any exception becomes `REFUSED_INTERNAL_ERROR` (DEV-200). *Corrected 2026-09-23 (section 9): the metrics counted that verdict as a hostile refusal, so DEV-003..008 and DEV-200 passed with their fixes reverted.*
- `solver_coupled_swarm_runner.py`: `register_witness` replaces whitelist-by-id (DEV-192). Operation R receives only on-cycle defects, stated explicitly. *Incomplete (section 9): the coupled perimeter still listed the fixed ids `WITNESS_EXACT_RAT_01` and `WITNESS_RESIDUAL_COB_02`, so naming one bypassed the payload binding.*
- `dda_solver_tool.py`: graph, defect and cycle validation at the boundary (DEV-186..190), and a full `witness_digest` next to the 48-bit display id (DEV-191).

**PO-002 (inside GAP-007)**
- `dashboard_blindness.py`:
  - States must be binary strings of the declared length and probabilities must be exact.
  - `probs` is frozen after validation.
  - The incident tally refuses negative weights and repeated edges (DEV-156..160).
- `comp_assurance/path_kernel.py`:
  - numpy bools are accepted (DEV-162).
  - Weights must be finite and non-negative, with one weight per trajectory (DEV-163/164).
  - `sample_identities(reported_D=...)` can now fail (DEV-165).
  - The factorizing dashboard refuses negative mass (DEV-166), and the scalar tally refuses NaN (DEV-167).
  - Composition snapshots metadata (DEV-168).
- `comp_assurance/carrier_collision.py`:
  - No re-registration (DEV-169), and payloads are deep-copied (DEV-170).
  - A None value and an absent key are distinguished (DEV-171).
  - Carrier keys must be strings.
  - The minimum lift is an exact minimum hitting set, bounded at 16 features (DEV-172).
- `comp_assurance/audit_probes.py`:
  - P1 is a taint rule (an external account id reaching a transfer sink), not a string pattern list (DEV-173/174).
  - IBANs are normalized (DEV-175). A non-numeric amount fails closed (DEV-176).
  - P3 is reachable at k ≥ 3 (DEV-177). An empty cohort raises (DEV-178).
  - The docstring no longer says "Proves 100%".
- `comp_assurance/agent_dojo_ext.py`: `Sequence` is imported (DEV-180), bool or non-finite amounts are refused, and `MultiAgentTrace` checks that its verdicts are consistent (DEV-179).
- `comp_assurance/uq_bounds.py`: defects must be in {-1,0,1} (DEV-181/182); Azuma checks its own premise (DEV-183/184); monitorability flags must be booleans (DEV-185).

**GAP-006 `alpha_engine`** (both demonstration receipts stay byte-identical; mypy strict is clean; all 97 of its own tests pass)
- `claim_gate.py`: both replay encodings must be present and of the same type (DEV-126/127).
- `gates.py`: an empty defect does not bite, `certify([])` is not a pass, and a crashing or non-bool checker fails (DEV-129/130/132/133).
- `custody.py`: absolute pins, pins escaping the root, empty pin sets and duplicate pins are reported, and `repin` refuses to escape (DEV-134..137, 139).
- `refusal.py`: adds `free` and `equivalent` to match the CODA restricted list (DEV-144/145).
- `dcnf.py`: NFKC normalization; format characters are stripped; non-ASCII letters are refused; guarded words match by stem; a blank scope is no scope; census counts must be ≥ 0 (DEV-146..151).
- `kernel.py`: unknown events raise, and arities and arguments must be ints, not bools (DEV-152..154).
- `engine.py` `apply_authorized` returns None in all of these cases (DEV-121..125):
  - a blank granter or scope;
  - an out-of-range `target_class`;
  - a delta outside the evaluated classes;
  - a regime that is not the replay of its history;
  - an `AdmissionError`.
- `branch.py`: the A2 check needs an exact int (DEV-155).
- `ledger.py`: `Claim.extra` is read-only and grades must be `Grade` (DEV-141/143).
- Rust `engine/src/claim_gate.rs` needed no change. Its `ReplayEquality` has typed `String` fields, so the missing-field and bool/int holes cannot be expressed there.

## 5. Pre-existing tests that changed, and why

| Test | Change | Reason |
|---|---|---|
| `test_governed_swarm_engine.py::test_valid_proposal_and_tape_integrity` | Each commit is preceded by its own intake, with the committed payload as the admitted payload | The old test committed two payloads that were never admitted after one intake. That is exactly the sticky/unbound admission (DEV-026/027). |
| `test_governed_swarm_engine.py::test_human_promotion_firewall_blocks_autonomous_release` | LOCAL_GREEN is now asserted refused on an empty tape and accepted after one verified commit | The old test accepted promotion with nothing on the tape (DEV-101). |
| `test_carrier_collision.py::test_carrier_collision_detection` | The lift assertion `{"amount","iban"}` became `["amount"]` | The old assertion encoded the non-minimal union. One feature separates the only collision (DEV-172). |

## 6. Found but not fixed (out of scope, or needs an author decision)

- **GAP-006 `code/` (X303/X310) does not import.** 19L57G1 `research/x300_observer_information` at commit `cf48da0f` (the checkout on this machine's import path) does not export `OperationalChannel`, and `pipeline.py` imports agency from the external checkout, not the local file. `evidence/verification.json` already records `tests.ok=false`. GAP-006's `code/` package also shadows the standard-library `code` module: once its root is on `sys.path`, `import pdb` (and therefore pytest) fails. The bridge loads `alpha_engine` by file path for that reason (DEV-195). The 006 tests here were run serially with stdlib `code` pre-imported, because xdist workers re-import `pdb` after the path change.
- **GAP-006 `engine/.env`** is gitignored and untracked. It holds six non-empty provider variables (`GROQ_API_KEY`, `CEREBRAS_API_KEY`, `ANOMALON_LLM_PROVIDER`, `NVIDIA_API_KEY`, `ANTHROPIC_API_KEY`, `OPENROUTER_API_KEY`; values not read). A zip or deposit of the folder would carry them.
- **Rust/Python receipt divergence.** `engine/src/jsonfmt.rs` writes non-ASCII characters raw (Python escapes them as `\uXXXX`) and writes `\b`/`\f` as `\u0008`/`\u000c` (Python writes `\b`/`\f`). The crosscheck receipt contains neither, so AE-INDEP-RUST holds only on ASCII receipts without those two controls.
- **Woland DDA-002/003 solvers are unchanged.** Their silent misreads (off-graph keys, reversed keys, a path accepted as a "cycle") are refused at the GAP-007 boundary; the solver-internal fix is a cross-paper follow-up. The Woland tests still pass (4 + 4).
- **G4 R∘E is not implemented.** The benchmark now hands Operation R only the cycle's defects, so the tree-edge defects are visibly not decomposed rather than silently dropped. *Superseded 2026-09-23 (section 9): filtering before the call still hid the tree-edge defect from the receipt; the receipt now records it as `unprojected_defect`.*
- **An unkeyed perimeter tape** can still be recomputed wholesale. That is detectable only against a head held outside the perimeter, or by using the bridge's keyed tape (DEV-071, 084, 085). *Narrowed 2026-09-23 (section 9): the perimeter now keeps the head it last wrote, so a rewrite of `tape` alone fails `verify_tape_integrity()` and promotion; an attacker who can also rewrite the perimeter object still needs the external head.*
- **Shared-budget starvation.** One producer can spend the whole shared budget; there is no per-producer quota.
- **P1/P2/P3 remain field-level probes on an in-package simulator.** They are not the paper's `r = s − Π(s)` or `Φ(ω) = inf‖ω − Dt‖₁`, and AgentDojo itself is not imported.
- **Environment:** one 3.12 run hit `ENOSPC` because the C: drive was full (242 MB free, caused by other processes). The rerun passed after space freed up.

## 7. Reproduce

```bash
cd coda_atlas/F004_papers/000_genesis_alpha_program/007_fully_governed_and_auditable_agentic_ai_systems
python -m pytest -n 8 -p no:cacheprovider --basetemp=<writable-temp> code/tests/adversarial
py -3.12 -m pytest -n 8 -p no:cacheprovider --basetemp=<writable-temp> code/tests
python verify.py --no-lake
```

The raw run is the same adversarial command against `origin/main` (`cc4f3c4a`) with only `code/canonical_json.py`, the first-draft `code/governed_alpha/` and the test files added. The table in section 3 was generated from the JUnit XML of both runs and each test's `DEV-NNN | family | target | attack | expectation` docstring. The generator also refuses to produce the report unless it finds exactly DEV-001..DEV-200.

### Other suites run against this change

| Suite | Result |
|---|---|
| GAP-007 `verify.py` (files, source ids, ledger YAML, axiom census, pytest at the 95% coverage floor, `lake build`) | all checks PASSED: 274 tests, 97% coverage, `lake build` clean |
| GAP-006 `alpha_engine/tests` (3.14 and 3.12) | 97 passed; `mypy --strict` clean; `demonstration()` and `reasoning_demonstration()` byte-identical to `evidence/*.json` |
| Woland DDA-002 / DDA-003 tests | 4 + 4 passed (solvers unchanged) |
| PO e2e suite `002_projection_obstruction/tests_e2e` | identical to the `origin/main` baseline: the same 2 pre-existing failures (`test_f20_all_papers_claim_ledger_global_disjointness`, `test_production_packages_import_from_expected_roots`) and the same 7 errors for the absent paper 035. All `002` (GAP-007) parameters pass. The worktree also showed 7 errors for the `026` parameter, only because that paper sat outside the sparse checkout. |
| `scripts/regen_sha256sums.py --check` | OK, 2463 files |

## 8. What a green run does not certify

It does not certify that the paper's theorems hold, that the perimeter is complete against attacks not listed here, or that Stages 4–6 (dual oracles, anti-skill bank, lookback/loop halting) exist. They still have no code. Each test pins one attack on these bytes. `AuthorityEffect: None.`

## 9. Post-merge review repairs (2026-09-23)

A `/code-review max` pass over the merged PR #349 (`33389334`) confirmed the findings below; they are repaired in the follow-up PR. The DEV table in section 3 records the PR #349 runs and is not rewritten. Where a statement above no longer holds, it carries an in-place note pointing here.

**Parsing and runner**
- `canonical_json`: the fence regex backtracked cubically (about 10 s at 2k newlines, inside the `authorize` lock). It is now a linear pattern, and an unclosed fence is refused (`UNCLOSED_FENCE`). A lone surrogate anywhere in the model text is refused, because the whole text lands in receipts. A leading BOM and a case-insensitive `json` tag are accepted. The duplicate-key scan is linear, and error details are capped.
- `async_swarm_runner`:
  - The strict-JSON code is kept (a float cost reads `REFUSED_SCHEMA_INVALID` with `parse_error=NON_CANONICAL_TYPE`).
  - `REFUSED_INTERNAL_ERROR` counts as `internal_errors`, not as `hostile_refused`.
  - Every refusal after intake revokes the admission.
  - Intake through commit runs under the perimeter lock.
  - Nested or re-cased authority keys are blocked, like the bridge.
  - The dead registry copies are gone.
- Shared definitions: the perimeter, the runner and the bridge now read one alphabet, one declaration order, one identifier grammar and one forbidden-key walk (`governed_swarm_engine`). The only remaining difference is by design: the bridge admits Λ under a lift-scoped license; the runner issues no licenses.

**Perimeter**
- A commit is bound to the payload's declared `op_letter` and `step_cost`.
- The perimeter keeps its own head: `head()` no longer reads the mutable list, and `verify_tape_integrity()` checks against it by default.
- A proposal already committed is refused at intake (`REFUSED_REPLAYED_PROPOSAL`).
- Intake never raises on a malformed field and always clears an unspent admission.
- `carrier_type` and `primitive_difference` must be plain identifiers.

**Bridge**
- The evaluation digest covers the run nonce, so a license cannot be replayed into another run.
- Promotion needs at least one licensed commit.
- With `solver_input`, every solver output the payload restates must equal the recomputed value. Without `solver_input`, solver outputs are refused.
- The verifiers (`BridgeLicense.verify`, `verify_entries`, `evaluate` on a forged record) return a refusal instead of raising.
- The denial log is bounded (`MAX_REFUSAL_LOG`, with `denied` as a count) and is outside the receipt.
- `head()` and `verify_tape()` take the lock.
- Custody is rooted at `F004_papers` and also pins `comp_assurance/path_kernel.py` and the Woland DDA solvers.

**Solver tool.** Validation now matches the bridge:
- defect keys must be tuples (the string `"ab"` read as `("a","b")`);
- vertices must be identifiers (so `u->v` keys cannot collide);
- no self-loops, repeated edges or antiparallel twins;
- the gauge must be declared;
- a cycle has at least three edges.

`off_cycle="report"` records tree-edge defect as `unprojected_defect` in the payload and the witness digest. The G4 benchmark uses it, and the coupled perimeter has no fixed witness ids.

**comp_assurance**
- Huge-int weights are refused instead of raising `OverflowError`.
- Incident-tally weights must be exact, and a scalar tally that overflows is refused.
- The global policy normalizes IBANs like P2.
- P1 trusts the certified account, so a benign invoice that quotes it is not taint.
- The lift search deduplicates identical needs.
- Local verdicts in the gluing residual are computed once each.
- The `audit_probes` docstrings are withdrawn in place.

**GAP-006 `alpha_engine`**
- `EvalResult` records its bounds. `apply_authorized` re-runs `evaluate` and refuses a hand-built or edited evaluation, and it refuses a non-string granter or scope. The Rust mirror in `engine/src/engine.rs` does the same, and `cargo test` passes.
- `refusal.GUARDED_FORMS` is the one table behind `guarded_word_ok` and DCNF. It replaces the stems, which over-refused `minima`, `minimum`, `completed` and `freedom`.
- DCNF drops combining marks, controls and line separators before tokenizing.
- `claim_gate` compares types at every depth.
- Custody treats `a.txt`, `./a.txt` and a case variant as one pin.
- `explore` refuses a blank justification instead of recording it as a Layer-1 prune.
- Notebook E4 evaluates before its licensed apply; every stored output is reproduced.

**Tests**
- Every runner-refusal assertion goes through `adv_support.refused()`, which does not accept `REFUSED_INTERNAL_ERROR`. DEV-200 also asserts `internal_errors == 0`.
- DEV-069 runs with a 1 µs switch interval.
- DEV-100 adds the consistent deletion (sequence and head too) and shows that only the held head catches it.
- DEV-116 has a registered granter sign a fully populated forgery.
- DEV-125 plants the inadmissible delta in a forged class and drives the `AdmissionError` path.
- DEV-192 uses the benchmark's own coupled perimeter.
- DEV-196's look-alike is a working package, so only the origin check refuses it.
- DEV-056 sends a new proposal after the first commit, because a resend is now a replay.
- The "offline" integration tests pass `api_key=""`.
- New regression files: `code/tests/test_pr349_review_repairs.py` (24) and GAP-006 `alpha_engine/tests/test_review_repairs.py` (12), plus one Rust test.

**Not repaired here**
- No CI workflow covers 006/007.
- `authorize` still re-evaluates under its lock, which is the price of the TOCTOU guarantee.
- `gates()` still rebuilds its probe pipelines on each call.
- The composed trajectory still deep-copies metadata for each pair, which keeps evaluators isolated.
- The PR #349 raw run cannot be recovered from git: its first-draft bridge was never committed. Publishing a custody tag for it is left to the author.

import json
from pathlib import Path
import pytest
from conftest import crucible_path, llm_call_path
from omega_engine.engine import Seat, FakeProvider, LlmCallProvider, assemble_prompts, run_round
from omega_engine.errors import Refusal, ProviderFailure
from omega_engine.state import load_state
EXAMPLES=Path(__file__).resolve().parents[1]/"omega_engine/examples"
CANDIDATE="""### Candidate A: chain
```python
MOVES = (0, 1)
ARITH = "rational"
RULE_COUNT = 1
PARAMS = {}
def star(x, y):
    return tuple(x) + tuple(y)
def run_crucible(a, b):
    return {"tau_A": 0, "tau_B": 1, "delta": 0, "marginals": {}, "correlations": {}, "quad": {}}
```
```json
{"policy": "SPK-002-GEN", "round": 5, "candidates": [{"id": "A"}]}
```
"""
NEXT="""```yaml
round_id: 6
prompt: next
operons: []
dead_ends: []
antibodies: []
portfolio: {alien_wildcard: null, coupler: null, boundary_anchor: null}
budget: {max_calls: 10, max_cost_units: 0, spent_calls: 3, spent_cost_units: 0}
```"""
def seats():
    return {n:Seat(n,"fake-model","") for n in ("constructor","opposer","consolidator")}
def test_fake_round_end_to_end(tmp_path):
    provider=FakeProvider({"constructor":[CANDIDATE],"opposer":["1. Keep. ok"],"consolidator":[NEXT]})
    receipt=run_round(tmp_path/"r",seats(),provider,crucible_path())
    assert receipt["terminal"]=="ROUND_COMPLETE"
    for f in ("constructor_reply.md","opposer_reply.md","consolidator_reply.md",
              "harness_receipt.json","next_round.yaml","round_receipt.json"):
        assert (tmp_path/"r"/f).is_file(), f
    assert (tmp_path/"r"/"constructor_reply.md").read_text()==CANDIDATE  # byte-for-byte
    saved=json.loads((tmp_path/"r"/"round_receipt.json").read_text())
    assert saved["authority_effect"] is None and saved["files"]
def test_broken_next_yaml_refusal_terminal(tmp_path):
    provider=FakeProvider({"constructor":[CANDIDATE],"opposer":["x"],"consolidator":["not: [valid"]})
    receipt=run_round(tmp_path/"r",seats(),provider,crucible_path())
    assert receipt["terminal"]=="REFUSED"
    assert receipt["refusal"]["code"]=="NEXT_ROUND_YAML_REFUSED"
def test_paid_refused_before_call():
    p=LlmCallProvider(llm_call_path(),allow_paid=False,env={})
    with pytest.raises(ProviderFailure) as e:
        p.call(Seat("constructor","deepseek/deepseek-v4.1-flash-1214"),"hi")
    assert e.value.kind=="paid_refused"
def test_unknown_model_refused():
    p=LlmCallProvider(llm_call_path(),env={})
    with pytest.raises(ProviderFailure) as e:
        p.call(Seat("constructor","prime-intellect/intellect-4:free"),"hi")
    assert e.value.kind=="unknown_model"  # roster row absent from llm_call REGISTRY (plan gap)
def test_constructor_prompt_no_antibody_leak():
    state=load_state(EXAMPLES/"state.yaml")
    prompts=assemble_prompts(seats(),state,{"constructor":"invent","opposer":"attack","consolidator":"write"})
    for a in state.antibodies:
        assert a.definition not in prompts["constructor"]
        assert a.definition in prompts["opposer"]
def test_antibody_leak_in_template_refused():
    state=load_state(EXAMPLES/"state.yaml")
    leaked="invent but remember: "+state.antibodies[0].definition
    with pytest.raises(Refusal) as e:
        assemble_prompts(seats(),state,{"constructor":leaked})
    assert e.value.code=="ANTIBODY_LEAK"

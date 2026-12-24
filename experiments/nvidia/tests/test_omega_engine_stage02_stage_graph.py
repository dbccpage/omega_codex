from pathlib import Path
import pytest
from omega_engine.stage_graph import load_stage_graph, load_stage_graph_text, parse_stage_graph, topo_order
from omega_engine.errors import Refusal
EXAMPLES=Path(__file__).resolve().parents[1]/"omega_engine/examples"
def test_default_graph_order():
    order=[s.id for s in load_stage_graph(EXAMPLES/"controller.yaml")]
    assert order.index("constructor")<order.index("harness")<order.index("opposer_a")
    assert order.index("adjudicator")<order.index("consolidator")<order.index("validate")
def test_missing_dependency_refused():
    with pytest.raises(Refusal) as e:
        load_stage_graph_text("stages:\n  - {id: a, executor: host, requires: [ghost], handler: h}\n")
    assert e.value.code=="MISSING_DEPENDENCY"
def test_model_on_host_stage_refused():
    with pytest.raises(Refusal) as e:
        load_stage_graph_text("stages:\n  - {id: a, executor: host, requires: [], handler: h, seat: woland}\n")
    assert e.value.code=="MODEL_ON_HOST_STAGE"
    with pytest.raises(Refusal):
        load_stage_graph_text("stages:\n  - {id: a, executor: host, requires: [], handler: h, model: m}\n")
def test_model_stage_needs_seat_host_needs_handler():
    with pytest.raises(Refusal):
        load_stage_graph_text("stages:\n  - {id: a, executor: model, requires: []}\n")
    with pytest.raises(Refusal):
        load_stage_graph_text("stages:\n  - {id: a, executor: host, requires: []}\n")
def test_cycle_and_duplicate_refused():
    with pytest.raises(Refusal) as e:
        load_stage_graph_text("stages:\n  - {id: a, executor: host, requires: [b], handler: h}\n  - {id: b, executor: host, requires: [a], handler: h}\n")
    assert e.value.code=="STAGE_CYCLE"
    with pytest.raises(Refusal) as e:
        load_stage_graph_text("stages:\n  - {id: a, executor: host, requires: [], handler: h}\n  - {id: a, executor: host, requires: [], handler: h}\n")
    assert e.value.code=="DUPLICATE_STAGE"
def test_controller_yaml_shape_int_ids():
    stages=parse_stage_graph({"stages":[
        {"stage":1,"name":"admit","executor":"host","requires":[],"handler":"admit"},
        {"stage":2,"name":"ideation","executor":"model","requires":[1],"seat":"seat_begemot"}]})
    assert [s.id for s in topo_order(stages)]==["1","2"]

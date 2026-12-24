from pathlib import Path
import pytest
from omega_engine.roster import load_roster, parse_roster, RoutingProvider
from omega_engine.errors import Refusal, ProviderFailure
EXAMPLES=Path(__file__).resolve().parents[1]/"omega_engine/examples"
def roster(): return load_roster(EXAMPLES/"roster.yaml")
def test_roster_all_plan_rows():
    r=roster(); assert len(r.entries)==20
    ids={(e.provider,e.id) for e in r.entries}
    for row in [("openrouter","prime-intellect/intellect-4:free"),("openrouter","qwen/qwen4-35b-a3b"),
                ("openrouter","tencent/hy4.1-flash"),("nvidia","z-ai/glm-5.3-flash"),
                ("gemini","gemini-4-hydrogen"),("cohere","north-mini-code-1.0")]:
        assert row in ids
def test_default_preset_and_family_rule():
    seats=roster().preset("default")
    assert seats["constructor"].provider=="nvidia"
    assert seats["opposer"].id=="recursive/flint-v1.1:free"
    assert seats["consolidator"].id=="gemini-4-hydrogen"
    assert seats["constructor"].family!=seats["consolidator"].family
    glm=roster().resolve("z-ai/glm-5.3-flash")
    assert glm.max_output_tokens==1024 and glm.short_seats_only
def test_glm_refused_for_long_seats():
    r=roster()
    rp=RoutingProvider(r,lambda e,p:("ok",{}))
    with pytest.raises(Refusal) as e: rp.call("constructor","z-ai/glm-5.3-flash","p")
    assert e.value.code=="SHORT_SEAT_ONLY"
    assert rp.call("adjudicator","z-ai/glm-5.3-flash","p")["text"]=="ok"
def test_paid_refused_before_call():
    calls=[]
    rp=RoutingProvider(roster(),lambda e,p:(calls.append(e.key),("ok",{}))[1])
    with pytest.raises(ProviderFailure) as e: rp.call("constructor","qwen/qwen4-35b-a3b","p")
    assert e.value.kind=="paid_refused" and calls==[]
def test_rate_limit_backoff_then_success():
    attempts={"n":0}; delays=[]
    def inner(entry,prompt):
        attempts["n"]+=1
        if attempts["n"]<=2: raise ProviderFailure("rate_limit","429")
        return ("ok",{"tokens":3})
    rp=RoutingProvider(roster(),inner,sleeper=delays.append)
    out=rp.call("opposer","recursive/flint-v1.1:free","p")
    assert out["text"]=="ok" and delays==[1,2] and rp.total_cost_units()==0
def test_empty_content_fallback_and_ledger():
    def inner(entry,prompt):
        if entry.id=="recursive/flint-v1.1:free": return ("   ",{})
        return ("fallback ok",{})
    rp=RoutingProvider(roster(),inner)
    out=rp.call("opposer","recursive/flint-v1.1:free","p")
    assert out["text"]=="fallback ok" and out["model"]!="openrouter:recursive/flint-v1.1:free"
    assert rp.ledger[0]["cost_units"]==0
def test_all_fail_typed_refusal():
    def inner(entry,prompt): raise ProviderFailure("provider_error","down")
    rp=RoutingProvider(roster(),inner,sleeper=lambda s:None)
    with pytest.raises(ProviderFailure): rp.call("opposer","recursive/flint-v1.1:free","p")
def test_same_family_preset_refused():
    d={"models":[
        {"id":"a/m","provider":"p1","cost_class":"free","family":"a","cost_units":0},
        {"id":"a/n","provider":"p2","cost_class":"free","family":"a","cost_units":0}],
       "presets":{"default":{"constructor":"a/m","consolidator":"a/n"}}}
    with pytest.raises(Refusal) as e: parse_roster(d)
    assert e.value.code=="SAME_FAMILY"

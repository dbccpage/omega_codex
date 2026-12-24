import pytest
from omega_engine.archive import validate_portfolio, validate_mutagens, apply_antibodies, sanctuary_status
from omega_engine.errors import Refusal
def test_portfolio_slots():
    p={"alien_wildcard":"OP1","coupler":None,"boundary_anchor":"OP2"}
    assert validate_portfolio(p,{"OP1","OP2"})==p
    with pytest.raises(Refusal): validate_portfolio({"alien_wildcard":"OP1","coupler":"OP1","boundary_anchor":None})
    with pytest.raises(Refusal): validate_portfolio({"alien_wildcard":None,"coupler":None})
    with pytest.raises(Refusal): validate_portfolio(p,{"OP1"})
def test_mutagens():
    assert validate_mutagens(["alien_substrate","sparsity"])
    with pytest.raises(Refusal) as e: validate_mutagens(["teleport"])
    assert e.value.code=="UNKNOWN_MUTAGEN"
def test_sanctuary_plan_check():
    # Seeded idea fails an antibody at round 1, survives in sanctuary, judged at round 3.
    idea=[{"idea_id":"seed","entered_round":1}]
    r1=apply_antibodies(idea,{"seed"},1)[0]
    r2=apply_antibodies(idea,{"seed"},2)[0]
    r3=apply_antibodies(idea,{"seed"},3)[0]
    assert r1["outcome"]=="protected_survives" and r2["outcome"]=="protected_survives"
    assert r3["outcome"]=="judged_rejected"
    assert apply_antibodies(idea,set(),3)[0]["outcome"]=="judged_kept"
    assert sanctuary_status(1,2)=="protected" and sanctuary_status(1,3)=="judged"
    with pytest.raises(Refusal): sanctuary_status(3,2)

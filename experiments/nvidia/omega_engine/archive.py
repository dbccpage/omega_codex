"""Stage 7: archive portfolio, mutagens, sanctuary. AuthorityEffect: None.
holds_on: exactly 3 portfolio slots (alien_wildcard/coupler/boundary_anchor),
one operon each or empty, no operon in two slots; known mutagen kinds only;
an idea entered at round r is protected in r and r+1 and judged at r+2.
Does not establish: that a protected idea is good, only that judgement is deferred.
"""
from __future__ import annotations
from .errors import Refusal, require_int, require_str, require_list
from .state import PORTFOLIO_KINDS, MUTAGEN_KINDS
def validate_portfolio(portfolio, operon_ids=None):
    if not isinstance(portfolio,dict): raise Refusal("TYPE_ERROR","portfolio must be mapping")
    if set(portfolio)!=set(PORTFOLIO_KINDS):
        raise Refusal("PORTFOLIO_SLOTS",f"slots must be exactly {PORTFOLIO_KINDS}")
    seen=set()
    for k in PORTFOLIO_KINDS:
        v=portfolio[k]
        if v is None: continue
        require_str(v,k,nonempty=True)
        if operon_ids is not None and v not in operon_ids:
            raise Refusal("PORTFOLIO_UNKNOWN_OPERON",v)
        if v in seen: raise Refusal("PORTFOLIO_DUPLICATE",v)
        seen.add(v)
    return {k:portfolio[k] for k in PORTFOLIO_KINDS}
def validate_mutagens(mutagens):
    require_list(mutagens,"mutagens")
    for m in mutagens:
        require_str(m,"mutagen",nonempty=True)
        if m not in MUTAGEN_KINDS: raise Refusal("UNKNOWN_MUTAGEN",m)
    if len(mutagens)!=len(set(mutagens)): raise Refusal("DUPLICATE_MUTAGEN","duplicate mutagen")
    return list(mutagens)
def sanctuary_status(entered_round, current_round):
    require_int(entered_round,"entered_round"); require_int(current_round,"current_round")
    if current_round<entered_round: raise Refusal("SANCTUARY_ROUND","current before entry")
    return "protected" if current_round-entered_round<2 else "judged"
def apply_antibodies(ideas, failing_ids, current_round):
    """ideas: [{idea_id, entered_round}]; failing_ids: host-checked antibody failures."""
    if not isinstance(ideas,list): raise Refusal("TYPE_ERROR","ideas must be list")
    if not isinstance(failing_ids,(set,list,tuple)): raise Refusal("TYPE_ERROR","failing_ids")
    seen=set(); out=[]
    for idea in ideas:
        if not isinstance(idea,dict) or set(idea)-{"idea_id","entered_round","text"} \
                or "idea_id" not in idea or "entered_round" not in idea:
            raise Refusal("SANCTUARY_SHAPE",f"bad idea record {idea!r}")
        require_str(idea["idea_id"],"idea_id",nonempty=True)
        if idea["idea_id"] in seen: raise Refusal("DUPLICATE_ID",idea["idea_id"])
        seen.add(idea["idea_id"])
        status=sanctuary_status(idea["entered_round"],current_round)
        failing=idea["idea_id"] in failing_ids
        if status=="protected": outcome="protected_survives"
        elif failing: outcome="judged_rejected"
        else: outcome="judged_kept"
        out.append({"idea_id":idea["idea_id"],"round":current_round,
                    "sanctuary":status,"failing":failing,"outcome":outcome,
                    "authority_effect":None})
    return out

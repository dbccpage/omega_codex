"""Stage 4: consolidator output host-validation. AuthorityEffect: None.
holds_on: proposed next state parses under stage-1 schema; antibody definitions
present; at most cap inlined antibodies per stage; no new dead end duplicating
an existing one (normalized text); no duplicate operon id/text; budget monotone.
Malformed output yields a typed Refusal, never a silent repair.
Does not establish: that proposed operons/antibodies are correct.
"""
from __future__ import annotations
import re
from .errors import Refusal, load_yaml_text
from .state import validate_state_dict
REFUSAL_CODES={"CONSOLIDATOR_EMPTY","CONSOLIDATOR_YAML","TYPE_ERROR","UNKNOWN_KEY","MISSING_KEY",
 "DUPLICATE_ID","BARE_ANTIBODY_DEFINITION","BARE_AB_REFERENCE","PORTFOLIO_UNKNOWN_OPERON",
 "PORTFOLIO_DUPLICATE","RANGE_ERROR","BUDGET_EXCEEDED","ANTIBODY_CAP_EXCEEDED",
 "DUPLICATE_DEAD_END","DUPLICATE_OPERON","BUDGET_NOT_MONOTONE","ROUND_NOT_ADVANCED",
 "UNKNOWN_MUTAGEN","DUPLICATE_MUTAGEN","SANCTUARY_ROUND","DUPLICATE_KEY","INPUT_TOO_LARGE",
 "ANTIBODY_REDEFINED","OPERON_REDEFINED","SANCTUARY_REDEFINED",
 "VERIFIED_RECORD_DISCARDED","DEAD_END_DISCARDED"}
def extract_yaml(text):
    if not isinstance(text,str) or not text.strip():
        raise Refusal("CONSOLIDATOR_EMPTY","empty consolidator output")
    m=re.search(r"```(?:yaml|yml)\n(.*?)```",text,re.S)
    return m.group(1) if m else text
def _norm(s): return re.sub(r"\s+"," ",s.strip().lower())
def validate_consolidation(previous, raw_text, antibody_cap=5):
    if type(antibody_cap) is not int or antibody_cap<0:
        raise Refusal("ANTIBODY_CAP_EXCEEDED","cap must be int >= 0")
    data=load_yaml_text(extract_yaml(raw_text),"CONSOLIDATOR_YAML")
    if not isinstance(data,dict): raise Refusal("TYPE_ERROR","consolidator output must be a mapping")
    nxt=validate_state_dict(data)
    if nxt.round_id<=previous.round_id:
        raise Refusal("ROUND_NOT_ADVANCED",f"{previous.round_id} -> {nxt.round_id}")
    for stage,ids in nxt.stage_antibodies.items():
        if len(ids)>antibody_cap:
            raise Refusal("ANTIBODY_CAP_EXCEEDED",f"stage {stage}: {len(ids)} > {antibody_cap}")
    prev_dead={_norm(d.text):d.id for d in previous.dead_ends}
    seen=set()
    for d in nxt.dead_ends:
        n=_norm(d.text)
        if n in seen: raise Refusal("DUPLICATE_DEAD_END",d.id)
        seen.add(n)
        if n in prev_dead and prev_dead[n]!=d.id:
            raise Refusal("DUPLICATE_DEAD_END",f"{d.id} duplicates existing {prev_dead[n]}")
    prev_op={_norm(o.text):o.id for o in previous.operons}; seen=set()
    for o in nxt.operons:
        n=_norm(o.text)
        if n in seen: raise Refusal("DUPLICATE_OPERON",o.id)
        seen.add(n)
        if n in prev_op and prev_op[n]!=o.id:
            raise Refusal("DUPLICATE_OPERON",f"{o.id} duplicates existing {prev_op[n]}")
    prev_ab={a.id:a.definition for a in previous.antibodies}
    for a in nxt.antibodies:
        if a.id in prev_ab and prev_ab[a.id]!=a.definition:
            raise Refusal("ANTIBODY_REDEFINED",a.id)
    prev_op_text={o.id:o.text for o in previous.operons}
    for o in nxt.operons:
        if o.id in prev_op_text and prev_op_text[o.id]!=o.text:
            raise Refusal("OPERON_REDEFINED",o.id)
    # custody: consolidation may add, never discard checked records
    nxt_op={o.id:o.text for o in nxt.operons}
    for o in previous.operons:
        if o.id not in nxt_op:
            raise Refusal("VERIFIED_RECORD_DISCARDED",
                          f"operon {o.id} dropped by consolidation")
    nxt_ab={a.id:a.definition for a in nxt.antibodies}
    for a in previous.antibodies:
        if a.id not in nxt_ab:
            raise Refusal("VERIFIED_RECORD_DISCARDED",
                          f"antibody {a.id} dropped by consolidation")
    nxt_dead={d.id:d.text for d in nxt.dead_ends}
    for d in previous.dead_ends:
        if d.id not in nxt_dead or nxt_dead[d.id]!=d.text:
            raise Refusal("DEAD_END_DISCARDED",
                          f"dead end {d.id} dropped/redefined by consolidation")
    nxt_sanc={x.idea_id for x in nxt.sanctuary}
    for x in previous.sanctuary:
        if x.idea_id not in nxt_sanc:
            raise Refusal("VERIFIED_RECORD_DISCARDED",
                          f"sanctuary {x.idea_id} dropped by consolidation")
    prev_sanc={x.idea_id:x.entered_round for x in previous.sanctuary}
    for x in nxt.sanctuary:
        if x.idea_id in prev_sanc and prev_sanc[x.idea_id]!=x.entered_round:
            raise Refusal("SANCTUARY_REDEFINED",x.idea_id)
    if (nxt.budget.spent_calls<previous.budget.spent_calls
        or nxt.budget.max_calls<previous.budget.max_calls
        or nxt.budget.max_cost_units<previous.budget.max_cost_units
        or nxt.budget.spent_cost_units<previous.budget.spent_cost_units
        or nxt.budget.max_calls<previous.budget.spent_calls
        or nxt.budget.max_cost_units<previous.budget.spent_cost_units):
        raise Refusal("BUDGET_NOT_MONOTONE","spent decreased or max below previous spent")
    return nxt

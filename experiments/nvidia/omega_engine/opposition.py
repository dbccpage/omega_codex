"""Stage 3: opposition and adjudication. AuthorityEffect: None.
holds_on: >=2 opposers; blind view inlines at most N antibody DEFINITIONS;
a Reject is effective only as a VALID_COUNTEREXAMPLE: a counter-witness
bound to the intended claim that the host replays. Rejection classes are
distinct: ASSERTION_ONLY (no witness), MALFORMED_WITNESS (unparseable),
INVALID_WITNESS (well-formed but false or for an unrelated claim),
CHECKER_FAILURE (evaluator unavailable/error), VALID_COUNTEREXAMPLE.
Only the last obstructs. Model code is never exec'd here.
Does not establish: that a Keep is correct, or that Woland's DISPOSITION binds.
"""
from __future__ import annotations
import json, re
from pathlib import Path
from .errors import Refusal, require_str, MAX_FIELD, MAX_ITEMS
from .verifiers import check_rational_claim
from .gate import gate
LINE=re.compile(r"^\s*(\d+)[.)]\s+\**\s*(Keep|Reject)\b(.*)$",re.I)
def parse_opposition(text):
    require_str(text,"opposition text")
    items=[]; seen=set()
    for line in text.splitlines():
        m=LINE.match(line)
        if m:
            n=int(m.group(1))
            if n in seen: raise Refusal("OPPOSITION_DUPLICATE",f"item {n} twice")
            seen.add(n)
            items.append({"n":n,"verdict":m.group(2).capitalize(),"text":line.strip()})
    if not items: raise Refusal("OPPOSITION_PARSE","no numbered Keep/Reject lines")
    if len(items)>MAX_ITEMS: raise Refusal("INPUT_TOO_LARGE","opposition items")
    return items
def extract_witness(text):
    require_str(text,"opposition text")
    hits=[]
    for line in text.splitlines():
        m=re.search(r"WITNESS:\s*(rational|crucible):\s*(.+)$",line)
        if m: hits.append((m.group(1),m.group(2).strip()))
    if len(hits)>1: raise Refusal("WITNESS_AMBIGUOUS","multiple WITNESS lines")
    return hits[0] if hits else None
def classify_witness(witness, intended_claim_id=None, intended_statement=None,
                     crucible_evaluator=None, allowed_dir=None):
    """Return (rejection_class, effective). Host replay only."""
    if witness is None: return "ASSERTION_ONLY",False
    kind,payload=witness
    # optional binding prefix: CLAIM_ID: <id> ; <payload>
    m=re.match(r"CLAIM_ID:\s*(\S+)\s*;\s*(.+)$",payload)
    if m:
        if intended_claim_id is not None and m.group(1)!=intended_claim_id:
            return "INVALID_WITNESS",False
        payload=m.group(2).strip()
    elif intended_claim_id is not None and kind=="rational" and intended_statement is None:
        return "INVALID_WITNESS",False  # unbound witness cannot obstruct a named claim
    if kind=="rational" and intended_claim_id is not None and intended_statement is None:
        return "INVALID_WITNESS",False  # CLAIM_ID assertion alone binds nothing
    if kind=="rational":
        if intended_statement is not None:
            # witness must be a counterexample statement about the intended
            # claim: it must mention the intended statement's sides or be
            # explicitly bound above; a true unrelated identity is invalid.
            norm=lambda s: re.sub(r"\s+"," ",s.strip())
            if not m and norm(payload)!=norm(intended_statement):
                # allow evaluation form: intended statement with bindings
                base=payload.split(" with ")[0]
                if norm(base)!=norm(intended_statement):
                    return "INVALID_WITNESS",False
        try:
            ok=bool(check_rational_claim(payload))
        except Refusal:
            return "MALFORMED_WITNESS",False
        return ("VALID_COUNTEREXAMPLE",True) if ok else ("INVALID_WITNESS",False)
    if kind=="crucible":
        if crucible_evaluator is None: return "CHECKER_FAILURE",False
        p=Path(payload)
        if allowed_dir is not None:
            try: p.resolve().relative_to(Path(allowed_dir).resolve())
            except ValueError: return "INVALID_WITNESS",False
        if not p.is_file(): return "MALFORMED_WITNESS",False
        try:
            verdict=crucible_evaluator(str(p)).get("verdict")
        except Exception:
            return "CHECKER_FAILURE",False
        if verdict=="FAIL": return "VALID_COUNTEREXAMPLE",True
        if verdict=="PASS": return "INVALID_WITNESS",False
        return "CHECKER_FAILURE",False
    return "MALFORMED_WITNESS",False
def replay_witness(witness, crucible_evaluator=None, allowed_dir=None):
    """Legacy boolean: True iff VALID_COUNTEREXAMPLE (unbound form)."""
    return classify_witness(witness,None,None,crucible_evaluator,allowed_dir)[1]
def blind_view(candidate_text, harness_receipt, antibodies, max_antibodies=5, forbidden=()):
    if type(max_antibodies) is not int or max_antibodies<0:
        raise Refusal("BLIND_VIEW_CAP","max_antibodies must be int >= 0")
    require_str(candidate_text,"candidate_text")
    chosen=list(antibodies)[:max_antibodies]
    parts=["## Candidate",candidate_text,"## Harness receipt",
           json.dumps(harness_receipt,indent=2,sort_keys=True,default=str),
           "## Antibodies (definitions)"]
    parts += [f"- {a.id}: {a.definition}" for a in chosen]
    view="\n".join(parts)
    if len(view)>MAX_FIELD: raise Refusal("INPUT_TOO_LARGE","blind view")
    for f in forbidden:
        if f and f in view: raise Refusal("BLIND_VIEW_LEAK",f"forbidden string present: {f!r}")
    return view
def adjudicate(opposer_texts, harness_verdict, crucible_evaluator=None, allowed_dir=None,
               woland_text=None, intended_claim_id=None, intended_statement=None):
    if not isinstance(opposer_texts,(list,tuple)) or len(opposer_texts)<2:
        raise Refusal("TOO_FEW_OPPOSERS","need >= 2 opposers")
    if harness_verdict not in ("PASS","FAIL","INCONCLUSIVE",None):
        raise Refusal("GATE_INPUT",f"bad harness_verdict {harness_verdict!r}")
    per=[]; effective=False; assertion_rejects=0
    for text in opposer_texts:
        items=parse_opposition(text); witness=extract_witness(text)
        rejects=[i for i in items if i["verdict"]=="Reject"]
        if rejects:
            cls,eff=classify_witness(witness,intended_claim_id,intended_statement,
                                     crucible_evaluator,allowed_dir)
        else:
            cls,eff=None,False
        assertion_rejects+=len(rejects) if cls=="ASSERTION_ONLY" else 0
        effective=effective or eff
        per.append({"items":items,"witness":witness,"effective_reject":eff,
                    "rejection_class":cls})
    g=gate(harness_verdict,effective_reject=effective)
    woland=parse_disposition(woland_text) if woland_text else None
    return {"opposers":per,"effective_reject":effective,
            "rejection_classes":[p["rejection_class"] for p in per],
            "assertion_only_rejects":assertion_rejects,
            "host_disposition":g["host_disposition"],"terminal":g["terminal"],
            "woland_disposition":woland,
            "disagreement":bool(woland and woland!=g["host_disposition"]),
            "authority_effect":None}
def parse_disposition(text):
    m=re.search(r"DISPOSITION(?:\s+\S+)?:\s*\**\s*(ACCEPT|REJECT)\b",text or "",re.I)
    if not m: raise Refusal("DISPOSITION_PARSE","no typed DISPOSITION: ACCEPT|REJECT")
    return m.group(1).upper()

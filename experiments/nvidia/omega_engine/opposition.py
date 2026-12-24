"""Stage 3: opposition and adjudication. AuthorityEffect: None.
holds_on: >=2 opposers; blind view inlines at most N antibody DEFINITIONS and
no other opposer text / constructor identity; numbered Keep/Reject lines in
the v0 02-opposer shape (src/omega_engine_v0/roles/02-opposer.md); a Reject is
effective only with a counter-witness the host replays (exact rational claim,
or a crucible candidate the harness FAILs). Model code is never exec'd here.
Does not establish: that a Keep is correct, or that Woland's DISPOSITION binds.
"""
from __future__ import annotations
import json, re
from pathlib import Path
from .errors import Refusal
from .verifiers import check_rational_claim
from .gate import gate
LINE=re.compile(r"^\s*(\d+)[.)]\s+\**\s*(Keep|Reject)\b(.*)$",re.I)
def parse_opposition(text):
    items=[]
    for line in text.splitlines():
        m=LINE.match(line)
        if m: items.append({"n":int(m.group(1)),"verdict":m.group(2).capitalize(),"text":line.strip()})
    if not items: raise Refusal("OPPOSITION_PARSE","no numbered Keep/Reject lines")
    return items
def extract_witness(text):
    for line in text.splitlines():
        m=re.search(r"WITNESS:\s*(rational|crucible):\s*(.+)$",line)
        if m: return (m.group(1),m.group(2).strip())
    return None
def replay_witness(witness, crucible_evaluator=None, allowed_dir=None):
    """Returns True iff host replay confirms the counter-witness."""
    if witness is None: return False
    kind,payload=witness
    if kind=="rational":
        try: return bool(check_rational_claim(payload))
        except Refusal: return False
    if kind=="crucible":
        if crucible_evaluator is None: return False
        p=Path(payload)
        if allowed_dir is not None:
            try: p.resolve().relative_to(Path(allowed_dir).resolve())
            except ValueError: return False
        if not p.is_file(): return False
        try: return crucible_evaluator(str(p)).get("verdict")=="FAIL"
        except Exception: return False
    return False
def blind_view(candidate_text, harness_receipt, antibodies, max_antibodies=5, forbidden=()):
    if type(max_antibodies) is not int or max_antibodies<0:
        raise Refusal("BLIND_VIEW_CAP","max_antibodies must be int >= 0")
    chosen=list(antibodies)[:max_antibodies]
    parts=["## Candidate",candidate_text,"## Harness receipt",
           json.dumps(harness_receipt,indent=2,sort_keys=True,default=str),
           "## Antibodies (definitions)"]
    parts += [f"- {a.id}: {a.definition}" for a in chosen]
    view="\n".join(parts)
    for f in forbidden:
        if f and f in view: raise Refusal("BLIND_VIEW_LEAK",f"forbidden string present: {f!r}")
    return view
def adjudicate(opposer_texts, harness_verdict, crucible_evaluator=None, allowed_dir=None, woland_text=None):
    if len(opposer_texts)<2: raise Refusal("TOO_FEW_OPPOSERS","need >= 2 opposers")
    per=[]; effective=False; assertion_rejects=0
    for text in opposer_texts:
        items=parse_opposition(text); witness=extract_witness(text)
        rejects=[i for i in items if i["verdict"]=="Reject"]
        eff=bool(rejects) and replay_witness(witness,crucible_evaluator,allowed_dir)
        assertion_rejects+=len(rejects) if not eff else 0
        effective=effective or eff
        per.append({"items":items,"witness":witness,"effective_reject":eff})
    g=gate(harness_verdict,effective_reject=effective)
    woland=parse_disposition(woland_text) if woland_text else None
    return {"opposers":per,"effective_reject":effective,
            "assertion_only_rejects":assertion_rejects,
            "host_disposition":g["host_disposition"],"terminal":g["terminal"],
            "woland_disposition":woland,
            "disagreement":bool(woland and woland!=g["host_disposition"]),
            "authority_effect":None}
def parse_disposition(text):
    m=re.search(r"DISPOSITION(?:\s+\S+)?:\s*\**\s*(ACCEPT|REJECT)\b",text or "",re.I)
    if not m: raise Refusal("DISPOSITION_PARSE","no typed DISPOSITION: ACCEPT|REJECT")
    return m.group(1).upper()

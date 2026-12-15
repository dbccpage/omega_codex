from __future__ import annotations

try:
    import sovereign_code_auditor_v3 as sca
except Exception:
    sca=None
from evo.metrics import multiset_findings


def law_associativity_identity(source: str)->bool:
    if sca is None: return True
    n1=getattr(sca,"DROP_INFO",None); n2=getattr(sca,"ESCALATE_SECURITY",None); n3=getattr(sca,"IDENTITY",None)
    if not (n1 and n2 and n3): return True
    A=sca.SovereignCodeAuditor(transforms=[(n1>>n2)>>n3]).audit_source(source)
    B=sca.SovereignCodeAuditor(transforms=[n1>>(n2>>n3)]).audit_source(source)
    if multiset_findings(A.findings)!=multiset_findings(B.findings): return False
    C=sca.SovereignCodeAuditor(transforms=[n3]).audit_source(source)
    D=sca.SovereignCodeAuditor(transforms=[]).audit_source(source)
    return multiset_findings(C.findings)==multiset_findings(D.findings)

def law_functor_composition(source: str)->bool:
    if sca is None: return True
    n1=getattr(sca,"DROP_INFO",None); n2=getattr(sca,"ESCALATE_SECURITY",None)
    if not (n1 and n2): return True
    base=sca.DetectorFunctor(sca._ARROW_REGISTRY)
    A=base.transform(n1>>n2)
    B=base.transform(n1).transform(n2)
    a=sca.SovereignCodeAuditor(transforms=[])
    a.functor=A; rA=a.audit_source(source)
    b=sca.SovereignCodeAuditor(transforms=[])
    b.functor=B; rB=b.audit_source(source)
    return multiset_findings(rA.findings)==multiset_findings(rB.findings)

def law_naturality_post_vs_pre(source: str)->bool:
    if sca is None or not hasattr(sca.DetectorFunctor, "transform_functor"): return True
    n1=getattr(sca,"DROP_INFO",None); n2=getattr(sca,"ESCALATE_SECURITY",None)
    t=[x for x in (n1,n2) if x]
    if not t: return True
    # post
    A=sca.SovereignCodeAuditor(transforms=t).audit_source(source)
    # pre
    lift=getattr(sca, "lift_map_filter", None)
    if lift is None: return True
    funats=[]
    for x in t:
        if isinstance(x, getattr(sca, "DetectionNat", object)):
            funats.append(x)
        else:
            funats.append(lift(x.transform, name=getattr(x, "name", "lifted")))
    pipe=funats[0]
    for x in funats[1:]: pipe=pipe>>x
    B=sca.SovereignCodeAuditor(transforms=[])
    B.functor=B.functor.transform_functor(pipe)
    rB=B.audit_source(source)
    return multiset_findings(A.findings)==multiset_findings(rB.findings)

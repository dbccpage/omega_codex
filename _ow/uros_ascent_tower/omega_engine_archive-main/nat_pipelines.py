from __future__ import annotations

try:
    import sovereign_code_auditor_v3 as sca
except Exception:
    sca=None

def to_functor_pipeline(transforms):
    if sca is None or not hasattr(sca, "DetectionNat") or not hasattr(sca, "lift_map_filter"):
        return None
    functor_nats=[]
    for t in transforms:
        if isinstance(t, sca.DetectionNat):
            functor_nats.append(t)
        elif isinstance(t, sca.NatTrans):
            functor_nats.append(sca.lift_map_filter(t.transform, name=getattr(t, "name", "lifted")))
    if not functor_nats: return None
    pipe=functor_nats[0]
    for t in functor_nats[1:]: pipe = pipe >> t
    return pipe

"""Stage 0-10 shared typed refusals. AuthorityEffect: None.
holds_on: every refusal carries a stable machine-readable code; YAML
duplicate keys are refused (safe_load would silently overwrite); inputs
are size-bounded before parsing.
Does not establish: that a refused input was malicious, only that it is inadmissible here.
"""
from __future__ import annotations
MAX_TEXT=1_000_000
MAX_ITEMS=10_000
MAX_FIELD=200_000
class Refusal(Exception):
    def __init__(self, code: str, message: str):
        super().__init__(f"{code}: {message}"); self.code=code; self.message=message
class ProviderFailure(Refusal):
    """kind: rate_limit | empty_content | provider_error | paid_refused | unknown_model"""
    def __init__(self, kind: str, message: str):
        super().__init__(f"PROVIDER_{kind.upper()}", message); self.kind=kind
def load_yaml_text(text, code="YAML_PARSE"):
    if not isinstance(text,str): raise Refusal("TYPE_ERROR","YAML input must be str")
    if len(text)>MAX_TEXT: raise Refusal("INPUT_TOO_LARGE",f"YAML input {len(text)} chars")
    try:
        import yaml
    except ImportError as e:
        raise Refusal("YAML_UNAVAILABLE","PyYAML is required and absent; failing closed") from e
    class Loader(yaml.SafeLoader): pass
    def construct_mapping(loader,node,deep=False):
        keys=[]
        for k,_ in node.value:
            kv=loader.construct_object(k,deep=True)
            try:
                if kv in keys: raise Refusal("DUPLICATE_KEY",f"duplicate YAML key {kv!r}")
                keys.append(kv)
            except TypeError:
                raise Refusal(code,"unhashable YAML key")
        return yaml.SafeLoader.construct_mapping(loader,node,deep=deep)
    Loader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG,construct_mapping)
    try:
        return yaml.load(text,Loader=Loader)
    except Refusal:
        raise
    except Exception as e:
        raise Refusal(code, f"YAML parse failed: {e}") from e
def dump_yaml(data):
    try:
        import yaml
    except ImportError as e:
        raise Refusal("YAML_UNAVAILABLE","PyYAML is required and absent; failing closed") from e
    return yaml.safe_dump(data, sort_keys=False, allow_unicode=True)
def require_int(v, field, code="TYPE_ERROR"):
    if type(v) is not int:  # bool is not int
        raise Refusal(code, f"{field} must be int, got {type(v).__name__}")
    return v
def require_str(v, field, code="TYPE_ERROR", nonempty=False):
    if not isinstance(v,str) or (nonempty and not v.strip()):
        raise Refusal(code, f"{field} must be {'non-empty ' if nonempty else ''}str")
    if len(v)>MAX_FIELD: raise Refusal("INPUT_TOO_LARGE",f"{field} too long")
    return v
def require_list(v, field, code="TYPE_ERROR"):
    if not isinstance(v,list): raise Refusal(code,f"{field} must be a list")
    if len(v)>MAX_ITEMS: raise Refusal("INPUT_TOO_LARGE",f"{field} {len(v)} items")
    return v
def check_keys(d, allowed, where, code="UNKNOWN_KEY", required=()):
    if not isinstance(d,dict): raise Refusal("TYPE_ERROR", f"{where} must be a mapping")
    extra=set(d)-set(allowed)
    if extra: raise Refusal(code, f"{where}: unknown keys {sorted(map(str,extra))}")
    missing=[k for k in required if k not in d]
    if missing: raise Refusal("MISSING_KEY",f"{where}: missing keys {missing}")

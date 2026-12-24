"""Stage 0-10 shared typed refusals. AuthorityEffect: None.
holds_on: every refusal carries a stable machine-readable code.
Does not establish: that a refused input was malicious, only that it is inadmissible here.
"""
from __future__ import annotations
class Refusal(Exception):
    def __init__(self, code: str, message: str):
        super().__init__(f"{code}: {message}"); self.code=code; self.message=message
class ProviderFailure(Refusal):
    """kind: rate_limit | empty_content | provider_error | paid_refused | unknown_model"""
    def __init__(self, kind: str, message: str):
        super().__init__(f"PROVIDER_{kind.upper()}", message); self.kind=kind
def load_yaml_text(text, code="YAML_PARSE"):
    try:
        import yaml
    except ImportError as e:
        raise Refusal("YAML_UNAVAILABLE","PyYAML is required and absent; failing closed") from e
    try:
        return yaml.safe_load(text)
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
    return v
def check_keys(d, allowed, where, code="UNKNOWN_KEY"):
    if not isinstance(d,dict): raise Refusal("TYPE_ERROR", f"{where} must be a mapping")
    extra=set(d)-set(allowed)
    if extra: raise Refusal(code, f"{where}: unknown keys {sorted(map(str,extra))}")

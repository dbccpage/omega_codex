"""Exact-rational residual grammar (Rust parser.rs semantics). No floats."""
import re
from fractions import Fraction
MAX_DECIMAL_EXPONENT = 4096
_DEC = re.compile(r"^([+-]?)(\d*)(?:\.(\d*))?(?:[eE]([+-]?\d+))?$")
class InvalidResidualText(ValueError): pass

def parse_residual_text(s):
    if not isinstance(s,str): raise InvalidResidualText(repr(s))
    t = s.strip()
    if t in ("","None"): return None
    if "/" in t:
        parts=t.split("/")
        if len(parts)!=2: raise InvalidResidualText(s)
        try: p,q=int(parts[0]),int(parts[1])
        except ValueError: raise InvalidResidualText(s) from None
        if q==0: raise InvalidResidualText(s)
        return Fraction(p,q)
    m=_DEC.match(t)
    if not m or not (m.group(2) or m.group(3)): raise InvalidResidualText(s)
    sign, ip, fp, exp = m.group(1), m.group(2) or "0", m.group(3) or "", int(m.group(4) or 0)
    if abs(exp) > MAX_DECIMAL_EXPONENT: raise InvalidResidualText(s)
    val = Fraction(int(ip+fp), 10**len(fp)) if (ip+fp) else Fraction(0)
    val = val * Fraction(10)**exp if exp>=0 else val / Fraction(10)**(-exp)
    return -val if sign=="-" else val

def parse_residual_json(v):
    if v is None: return None
    if isinstance(v,bool) or isinstance(v,(list,dict,float)): raise InvalidResidualText(repr(v))
    if isinstance(v,int): return Fraction(v)
    return parse_residual_text(v)

def format_rational(fr):
    return str(fr.numerator) if fr.denominator==1 else f"{fr.numerator}/{fr.denominator}"

def contraction(initial_total, terminal_total):
    if initial_total is None or terminal_total is None: return ("unknown",None)
    delta = terminal_total - initial_total
    effect = "exact" if terminal_total==0 else "contractive" if delta<0 else "non_contractive"
    return (effect, delta)

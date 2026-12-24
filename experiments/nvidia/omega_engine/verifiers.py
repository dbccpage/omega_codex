"""Stage 6: host verifiers per crucible. AuthorityEffect: None.
holds_on: exact Fraction/integer arithmetic only; Lean PASS only on exit 0 of
the exact file with no sorry/admit/axiom scan hit; absent lean is INCONCLUSIVE.
Does not establish: mathematical truth beyond each checker's stated finite/exact scope.
"""
from __future__ import annotations
import ast, json, math, re, shutil, subprocess, sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from .errors import Refusal
@dataclass
class VerifierResult:
    verdict:str; evidence_class:str; detail:str=""; authority:None=None
    def __post_init__(self):
        if self.verdict not in ("PASS","FAIL","INCONCLUSIVE"): raise Refusal("VERIFIER_VERDICT",self.verdict)
        self.authority=None
# --- exact rational expression evaluation (AST whitelist) ---
def eval_rational(expr, bindings=None):
    """Evaluate +,-,*,/, integer **, unary -, names bound to rational literals. No calls/attrs."""
    bindings=bindings or {}
    try: tree=ast.parse(expr.strip(),mode="eval")
    except SyntaxError as e: raise Refusal("WITNESS_PARSE",str(e)) from e
    def ev(n):
        if isinstance(n,ast.Expression): return ev(n.body)
        if isinstance(n,ast.Constant):
            if type(n.value) is int: return Fraction(n.value)
            raise Refusal("WITNESS_NODE",f"constant {type(n.value).__name__} refused (exact ints only)")
        if isinstance(n,ast.Name):
            if n.id not in bindings: raise Refusal("WITNESS_NAME",f"unbound name {n.id}")
            v=bindings[n.id]
            if isinstance(v,Fraction): return v
            if type(v) is int: return Fraction(v)
            raise Refusal("WITNESS_NAME",f"binding {n.id} is not exact rational")
        if isinstance(n,ast.UnaryOp) and isinstance(n.op,(ast.USub,ast.UAdd)):
            v=ev(n.operand); return -v if isinstance(n.op,ast.USub) else v
        if isinstance(n,ast.BinOp) and isinstance(n.op,(ast.Add,ast.Sub,ast.Mult,ast.Div,ast.Pow)):
            a,b=ev(n.left),ev(n.right)
            if isinstance(n.op,ast.Add): return a+b
            if isinstance(n.op,ast.Sub): return a-b
            if isinstance(n.op,ast.Mult): return a*b
            if isinstance(n.op,ast.Div):
                if b==0: raise Refusal("WITNESS_DIV_ZERO","division by zero")
                return a/b
            if b.denominator!=1 or abs(b)>64: raise Refusal("WITNESS_POW","exponent must be integer with |e|<=64")
            if a==0 and b<0: raise Refusal("WITNESS_DIV_ZERO","0 to negative power")
            return a**int(b)
        raise Refusal("WITNESS_NODE",f"node {type(n).__name__} refused")
    return ev(tree)
def parse_rational_literal(s):
    s=s.strip()
    m=re.fullmatch(r"([+-]?\d+)(?:\s*/\s*(\d+))?",s)
    if not m: raise Refusal("WITNESS_LITERAL",f"not a rational literal: {s!r}")
    den=int(m.group(2)) if m.group(2) else 1
    if den==0: raise Refusal("WITNESS_DIV_ZERO","zero denominator")
    return Fraction(int(m.group(1)),den)
def check_rational_claim(claim):
    """'expr OP expr [with x=1/2, y=3]' OP in ==,!=,<,<=,>,>=. Returns bool (host replay)."""
    bindings={}
    if " with " in claim:
        claim,bind=claim.rsplit(" with ",1)
        for part in bind.split(","):
            if "=" not in part: raise Refusal("WITNESS_BINDING",part)
            k,v=part.split("=",1); bindings[k.strip()]=parse_rational_literal(v)
    m=re.match(r"^(.*?)(==|!=|<=|>=|<|>)(.*)$",claim.strip())
    if not m: raise Refusal("WITNESS_CLAIM","no comparison operator")
    lhs=eval_rational(m.group(1),bindings); rhs=eval_rational(m.group(3),bindings); op=m.group(2)
    return {"==":lhs==rhs,"!=":lhs!=rhs,"<":lhs<rhs,"<=":lhs<=rhs,">":lhs>rhs,">=":lhs>=rhs}[op]
# --- polynomial identity over Q ---
def _poly(expr):
    try: tree=ast.parse(expr.strip(),mode="eval")
    except SyntaxError as e: raise Refusal("POLY_PARSE",str(e)) from e
    def norm(p): return {k:v for k,v in p.items() if v!=0}
    def add(a,b,s=1):
        out=dict(a)
        for k,v in b.items(): out[k]=out.get(k,Fraction(0))+s*v
        return norm(out)
    def mul(a,b):
        out={}
        for ka,va in a.items():
            for kb,vb in b.items():
                d=dict(ka)
                for var,e in kb: d[var]=d.get(var,0)+e
                key=tuple(sorted(d.items())); out[key]=out.get(key,Fraction(0))+va*vb
        return norm(out)
    def ev(n):
        if isinstance(n,ast.Expression): return ev(n.body)
        if isinstance(n,ast.Constant) and type(n.value) is int:
            return {():Fraction(n.value)} if n.value else {}
        if isinstance(n,ast.Name): return {((n.id,1),):Fraction(1)}
        if isinstance(n,ast.UnaryOp) and isinstance(n.op,(ast.USub,ast.UAdd)):
            p=ev(n.operand); return {k:-v for k,v in p.items()} if isinstance(n.op,ast.USub) else p
        if isinstance(n,ast.BinOp):
            if isinstance(n.op,ast.Add): return add(ev(n.left),ev(n.right))
            if isinstance(n.op,ast.Sub): return add(ev(n.left),ev(n.right),-1)
            if isinstance(n.op,ast.Mult): return mul(ev(n.left),ev(n.right))
            if isinstance(n.op,ast.Div):
                den=ev(n.right)
                if set(den)-{()} or den.get((),Fraction(0))==0:
                    raise Refusal("POLY_DIV","division only by nonzero constant")
                c=den[()]; return {k:v/c for k,v in ev(n.left).items()}
            if isinstance(n.op,ast.Pow):
                e=ev(n.right)
                if set(e)-{()} : raise Refusal("POLY_POW","exponent must be constant")
                evv=e.get((),Fraction(0))
                if evv.denominator!=1 or evv<0 or evv>32: raise Refusal("POLY_POW","exponent int 0..32")
                out={():Fraction(1)}; base=ev(n.left)
                for _ in range(int(evv)): out=mul(out,base)
                return out
        raise Refusal("POLY_NODE",f"node {type(n).__name__} refused")
    return ev(tree)
class RationalIdentityVerifier:
    name="rational_identity"
    def verify(self, claim):
        try:
            if "==" not in claim: raise Refusal("POLY_CLAIM","identity needs ==")
            lhs,rhs=claim.split("==",1)
            ok=_poly(lhs)==_poly(rhs)
            return VerifierResult("PASS" if ok else "FAIL","exact_rational_identity",claim.strip())
        except Refusal as e:
            return VerifierResult("INCONCLUSIVE","exact_rational_identity",f"{e.code}: {e.message}")
class AlgebraicVerifier:
    """Check sum coeffs[i]*(a+b*sqrt(d))^i == 0 exactly via pair arithmetic."""
    name="algebraic"
    def verify(self, a, b, d, coeffs):
        try:
            if type(d) is not int or d<=1: raise Refusal("ALG_D","d must be int > 1")
            r=math.isqrt(d)
            if r*r==d: raise Refusal("ALG_D","d must be non-square")
            a=Fraction(a) if type(a) is int else a; b=Fraction(b) if type(b) is int else b
            if not isinstance(a,Fraction) or not isinstance(b,Fraction): raise Refusal("ALG_TYPE","a,b exact rational")
            if not coeffs or any(type(c) is not int for c in coeffs): raise Refusal("ALG_COEFFS","integer coeffs")
            # Horner in pair arithmetic (x + y sqrt d)
            x,y=Fraction(0),Fraction(0)
            for c in reversed(coeffs):
                x,y = x*a + y*b*d + c, x*b + y*a
            ok=(x==0 and y==0)
            return VerifierResult("PASS" if ok else "FAIL","exact_algebraic",f"residual=({x},{y}) d={d}")
        except Refusal as e:
            return VerifierResult("INCONCLUSIVE","exact_algebraic",f"{e.code}: {e.message}")
class CrucibleVerifier:
    name="crucible"
    def __init__(self, crucible_path, timeout=60):
        self.crucible_path=str(crucible_path); self.timeout=timeout
    def verify(self, candidate_path):
        if not Path(candidate_path).is_file() or not Path(self.crucible_path).is_file():
            return VerifierResult("INCONCLUSIVE","crucible_harness","missing candidate or crucible file")
        try:
            p=subprocess.run([sys.executable,self.crucible_path,"run",str(candidate_path)],
                             capture_output=True,text=True,timeout=self.timeout)
        except subprocess.TimeoutExpired:
            return VerifierResult("INCONCLUSIVE","crucible_harness","timeout")
        try: receipt=json.loads(p.stdout)
        except Exception:
            return VerifierResult("INCONCLUSIVE","crucible_harness",f"unparseable harness output rc={p.returncode}")
        v=receipt.get("verdict")
        if v not in ("PASS","FAIL","INCONCLUSIVE"):
            return VerifierResult("INCONCLUSIVE","crucible_harness",f"bad verdict {v!r}")
        return VerifierResult(v,"crucible_harness",f"checks={len(receipt.get('checks',[]))}")
class LeanReplayVerifier:
    name="lean_replay"
    def __init__(self, lean_binary=None, timeout=120):
        self.lean=lean_binary or shutil.which("lean"); self.timeout=timeout
    def verify(self, path):
        p=Path(path)
        if not p.is_file(): return VerifierResult("INCONCLUSIVE","lean_replay","missing file")
        text=p.read_text(encoding="utf-8",errors="replace")
        if re.search(r"(?m)^\s*(sorry|admit)\b",text) or re.search(r"(?m)^\s*axiom\b",text) or re.search(r"\bsorry\b",text):
            return VerifierResult("FAIL","lean_replay","refused: sorry/admit/axiom present")
        if not self.lean:
            return VerifierResult("INCONCLUSIVE","lean_replay","lean binary absent; NOT_RUN")
        try:
            r=subprocess.run([self.lean,str(p)],capture_output=True,text=True,timeout=self.timeout)
        except subprocess.TimeoutExpired:
            return VerifierResult("INCONCLUSIVE","lean_replay","timeout")
        except OSError as e:
            return VerifierResult("INCONCLUSIVE","lean_replay",
                                  f"lean binary unavailable ({e}); NOT_RUN")
        out=(r.stdout or "")+(r.stderr or "")
        if "sorryAx" in out:
            return VerifierResult("FAIL","lean_replay",
                                  f"refused: sorryAx in lean output exit={r.returncode}")
        return VerifierResult("PASS" if r.returncode==0 else "FAIL","lean_replay",
                              f"exit={r.returncode} {out.strip()[-300:]}")
class VerifierRegistry:
    def __init__(self): self._v={}
    def register(self, verifier):
        if verifier.name in self._v: raise Refusal("DUPLICATE_VERIFIER",verifier.name)
        self._v[verifier.name]=verifier; return verifier
    def get(self,name):
        if name not in self._v: raise Refusal("UNKNOWN_VERIFIER",name)
        return self._v[name]
    def names(self): return sorted(self._v)

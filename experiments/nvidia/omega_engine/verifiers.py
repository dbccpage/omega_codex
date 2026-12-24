"""Stage 6: host verifiers per crucible. AuthorityEffect: None.
holds_on: exact Fraction/integer arithmetic only. A verification is an
explicit VerificationRequest (stable claim_id, canonical claim, witness,
host-selected checker identity+version+config) and a VerificationResult
bound to that exact request; a result for another claim/witness/checker
does not transfer. The identity checker is synthetic plumbing only and
can never authorize VERIFIED / OPEN_OBSTRUCTION. Lean PASS requires the
host-expected declaration+statement, exit 0, and an axiom audit within
the host-approved axiom set; absent binary/audit is INCONCLUSIVE.
Rejection classes: ASSERTION_ONLY, MALFORMED_WITNESS, INVALID_WITNESS,
CHECKER_FAILURE, VALID_COUNTEREXAMPLE. Only the last can obstruct.
Does not establish: mathematical truth beyond each checker's stated
finite/exact scope, or epistemic correctness of any claim.
"""
from __future__ import annotations
import ast, hashlib, json, math, os, re, shutil, subprocess, sys, tempfile
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from .errors import Refusal
REJECTION_CLASSES=("ASSERTION_ONLY","MALFORMED_WITNESS","INVALID_WITNESS",
                   "CHECKER_FAILURE","VALID_COUNTEREXAMPLE")
# Typed mathematical outcomes, independent of verdict/terminal/origin.
OUTCOMES=("IDENTITY_PROVED","IDENTITY_REFUTED","COUNTEREXAMPLE_CHECKED",
          "INSTANCE_CHECKED","INSTANCE_REFUTED","CLAIM_CHECKED",
          "SYNTHETIC_ASSERTION","UNSUPPORTED","INCONCLUSIVE")
REFUTATION_OUTCOMES=("IDENTITY_REFUTED","COUNTEREXAMPLE_CHECKED")
EXECUTION_ORIGINS=("SYNTHETIC","LIVE","HOST")
def status_fields(outcome,synthetic=False,execution_origin=None,replay_level="NOT_REPLAYED"):
    """Independent fields; no one implies another. Synthetic VERIFIED
    (a terminal, elsewhere) never implies live research status."""
    origin=execution_origin or ("SYNTHETIC" if synthetic else "HOST")
    if origin not in EXECUTION_ORIGINS: raise Refusal("EXECUTION_ORIGIN",str(origin))
    math={"IDENTITY_PROVED":"PROVED","CLAIM_CHECKED":"CHECKED",
          "INSTANCE_CHECKED":"INSTANCE_CHECKED",
          "IDENTITY_REFUTED":"REFUTED","COUNTEREXAMPLE_CHECKED":"REFUTED",
          "INSTANCE_REFUTED":"INSTANCE_REFUTED"}.get(outcome,"NOT_ESTABLISHED")
    if synthetic: math="NOT_ESTABLISHED"
    return {"mathematical_status":math,"execution_origin":origin,
            "replay_level":replay_level,"research_status":"NOT_ESTABLISHED",
            "authority_effect":None}
def canonical(obj):
    """Canonical JSON-able form; floats and non-str keys refused (exactness)."""
    if obj is None or type(obj) in (str,int,bool): return obj
    if isinstance(obj,Fraction): return {"$fraction":f"{obj.numerator}/{obj.denominator}"}
    if isinstance(obj,(list,tuple)): return [canonical(v) for v in obj]
    if isinstance(obj,dict):
        out={}
        for k,v in obj.items():
            if not isinstance(k,str): raise Refusal("CANONICAL_TYPE",f"key {k!r} not str")
            out[k]=canonical(v)
        return {k:out[k] for k in sorted(out)}
    raise Refusal("CANONICAL_TYPE",f"{type(obj).__name__} has no canonical form here")
def canonical_json(obj):
    return json.dumps(canonical(obj),sort_keys=True,separators=(",",":"))
def _norm_stmt(s):
    return re.sub(r"\s+"," ",str(s).strip())
def canonical_claim(claim):
    if not isinstance(claim,dict): raise Refusal("CLAIM_SHAPE","claim must be a mapping")
    c=canonical(claim)
    if not isinstance(c.get("kind"),str) or not c["kind"]:
        raise Refusal("CLAIM_SHAPE","claim.kind required")
    if "statement" in c: c["statement"]=_norm_stmt(c["statement"])
    return c
@dataclass(frozen=True)
class VerificationRequest:
    claim_id:str; claim:dict; witness:dict|None
    checker_name:str; checker_version:str; checker_config:dict=field(default_factory=dict)
    def __post_init__(self):
        if not isinstance(self.claim_id,str) or not self.claim_id.strip():
            raise Refusal("CLAIM_ID","claim_id must be non-empty str")
        object.__setattr__(self,"claim",canonical_claim(self.claim))
        if self.witness is not None and not isinstance(self.witness,dict):
            raise Refusal("WITNESS_SHAPE","witness must be a mapping or None")
        object.__setattr__(self,"witness",canonical(self.witness) if self.witness is not None else None)
        for n in ("checker_name","checker_version"):
            v=getattr(self,n)
            if not isinstance(v,str) or not v.strip(): raise Refusal("CHECKER_IDENTITY",n)
        object.__setattr__(self,"checker_config",canonical(self.checker_config or {}))
    @property
    def request_id(self):
        return hashlib.sha256(canonical_json(self.to_dict()).encode()).hexdigest()
    def to_dict(self):
        return {"claim_id":self.claim_id,"claim":self.claim,"witness":self.witness,
                "checker_name":self.checker_name,"checker_version":self.checker_version,
                "checker_config":self.checker_config}
    @classmethod
    def from_dict(cls,d):
        if not isinstance(d,dict): raise Refusal("REQUEST_SHAPE","request must be mapping")
        return cls(d.get("claim_id"),d.get("claim"),d.get("witness"),
                   d.get("checker_name"),d.get("checker_version"),d.get("checker_config") or {})
@dataclass(frozen=True)
class VerificationResult:
    request_id:str; claim_id:str; claim:dict; witness:dict|None
    checker_name:str; checker_version:str; checker_config:dict
    verdict:str; evidence_class:str; rejection_class:str|None=None
    detail:str=""; synthetic:bool=False; authority:None=None
    outcome:str="INCONCLUSIVE"; execution_origin:str|None=None
    replay_level:str="NOT_REPLAYED"
    def __post_init__(self):
        if self.verdict not in ("PASS","FAIL","INCONCLUSIVE"):
            raise Refusal("VERIFIER_VERDICT",str(self.verdict))
        if self.rejection_class is not None and self.rejection_class not in REJECTION_CLASSES:
            raise Refusal("REJECTION_CLASS",str(self.rejection_class))
        if type(self.synthetic) is not bool: raise Refusal("TYPE_ERROR","synthetic must be bool")
        if self.outcome not in OUTCOMES: raise Refusal("OUTCOME",str(self.outcome))
        if self.synthetic and self.outcome not in ("SYNTHETIC_ASSERTION","INCONCLUSIVE","UNSUPPORTED"):
            raise Refusal("OUTCOME","synthetic result cannot carry a mathematical outcome")
        object.__setattr__(self,"authority",None)
        object.__setattr__(self,"_status",status_fields(
            self.outcome,self.synthetic,self.execution_origin,self.replay_level))
        object.__setattr__(self,"execution_origin",self._status["execution_origin"])
    def binds(self,request):
        return (self.request_id==request.request_id and self.claim_id==request.claim_id
                and canonical(self.claim)==request.claim
                and canonical(self.witness)==request.witness
                and self.checker_name==request.checker_name
                and self.checker_version==request.checker_version
                and canonical(self.checker_config)==request.checker_config)
    @property
    def status(self): return dict(self._status)
    @property
    def mathematical_status(self): return self._status["mathematical_status"]
    @property
    def research_status(self): return self._status["research_status"]
    @property
    def authority_effect(self): return None
    def to_dict(self):
        return {"request_id":self.request_id,"claim_id":self.claim_id,"claim":self.claim,
                "witness":self.witness,"checker_name":self.checker_name,
                "checker_version":self.checker_version,"checker_config":self.checker_config,
                "verdict":self.verdict,"evidence_class":self.evidence_class,
                "rejection_class":self.rejection_class,"detail":self.detail,
                "synthetic":self.synthetic,"outcome":self.outcome,**self._status}
    @classmethod
    def from_dict(cls,d):
        if not isinstance(d,dict): raise Refusal("RESULT_SHAPE","result must be mapping")
        return cls(d.get("request_id"),d.get("claim_id"),d.get("claim"),d.get("witness"),
                   d.get("checker_name"),d.get("checker_version"),d.get("checker_config") or {},
                   d.get("verdict"),d.get("evidence_class"),d.get("rejection_class"),
                   d.get("detail",""),d.get("synthetic",False),
                   outcome=d.get("outcome","INCONCLUSIVE"),
                   execution_origin=d.get("execution_origin"),
                   replay_level=d.get("replay_level","NOT_REPLAYED"))
@dataclass
class VerifierResult:
    """Legacy module-level result; not bound to a request, authorizes nothing."""
    verdict:str; evidence_class:str; detail:str=""; authority:None=None
    def __post_init__(self):
        if self.verdict not in ("PASS","FAIL","INCONCLUSIVE"): raise Refusal("VERIFIER_VERDICT",self.verdict)
        self.authority=None
class Checker:
    name="checker"; version="1"; synthetic=False; evidence_class="host_checker"
    @property
    def config(self): return {}
    def request(self,claim_id,claim,witness):
        return VerificationRequest(claim_id,claim,witness,self.name,self.version,self.config)
    def _result(self,request,verdict,rejection=None,detail="",outcome=None):
        if outcome is None:
            outcome=("SYNTHETIC_ASSERTION" if self.synthetic else
                     "CLAIM_CHECKED" if verdict=="PASS" else "INCONCLUSIVE")
        return VerificationResult(request.request_id,request.claim_id,request.claim,
            request.witness,request.checker_name,request.checker_version,
            request.checker_config,verdict,self.evidence_class,rejection,detail,
            self.synthetic,outcome=outcome)
    def _check_identity(self,request):
        if (request.checker_name!=self.name or request.checker_version!=self.version
                or canonical(request.checker_config)!=canonical(self.config)):
            return self._result(request,"INCONCLUSIVE","CHECKER_FAILURE",
                                "request checker identity/config does not match host-selected checker")
        return None
    def check(self,request): raise NotImplementedError
class IdentityChecker(Checker):
    """Synthetic plumbing only: echoes an asserted verdict. Never evidence."""
    name="identity_synthetic"; version="1"; synthetic=True
    evidence_class="synthetic_plumbing_only"
    def check(self,request):
        bad=self._check_identity(request)
        if bad: return bad
        asserted=(request.witness or {}).get("asserted_verdict")
        if asserted not in ("PASS","FAIL","INCONCLUSIVE"):
            return self._result(request,"INCONCLUSIVE","MALFORMED_WITNESS",
                                "synthetic identity witness needs asserted_verdict")
        return self._result(request,asserted,None,
                            "SYNTHETIC PLUMBING ONLY: asserted verdict echoed, nothing checked")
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

POLY_SEMANTICS={"domain":"Q^n, every variable unrestricted over Q",
  "grammar":"polynomial: +,-,*, division by nonzero constant only, "
            "natural power <=32, integer constants, variables",
  "kind":"polynomial_identity","definedness":"total on Q^n",
  "normalization":"exact Fraction coefficients, monomial->coefficient map",
  "rational_functions":"unsupported: x/x=1 is not an unrestricted "
                       "identity over Q (undefined at x=0)"}
class RationalIdentityChecker(Checker):
    name="rational_identity"; version="3"; evidence_class="exact_rational_identity"
    @property
    def config(self): return {"semantics":POLY_SEMANTICS}
    def check(self,request):
        bad=self._check_identity(request)
        if bad: return bad
        claim=request.claim
        if claim.get("kind")!="rational_identity" or not claim.get("statement"):
            return self._result(request,"INCONCLUSIVE","MALFORMED_WITNESS","claim kind/statement")
        w=request.witness
        if not w or w.get("kind")!="rational_identity" or not w.get("statement"):
            return self._result(request,"INCONCLUSIVE","MALFORMED_WITNESS","witness missing")
        if _norm_stmt(w["statement"])!=claim["statement"]:
            return self._result(request,"FAIL","INVALID_WITNESS",
                                "witness statement substituted/unrelated to claim")
        sem=claim.get("semantics")
        if sem is not None and canonical(sem)!=canonical(POLY_SEMANTICS):
            return self._result(request,"INCONCLUSIVE",None,
                "claim semantics differ from checker semantics; unsupported",
                outcome="UNSUPPORTED")
        try:
            if "==" not in claim["statement"]: raise Refusal("POLY_CLAIM","identity needs ==")
            lhs,rhs=claim["statement"].split("==",1)
            ok=_poly(lhs)==_poly(rhs)
        except Refusal as e:
            if e.code=="POLY_DIV":
                return self._result(request,"INCONCLUSIVE",None,
                    "UNSUPPORTED rational function: division by non-constant; "
                    "not an unrestricted polynomial identity over Q "
                    "(definedness not total)",outcome="UNSUPPORTED")
            return self._result(request,"INCONCLUSIVE","MALFORMED_WITNESS",f"{e.code}: {e.message}")
        if ok: return self._result(request,"PASS",None,
            "polynomial normal forms equal over Q^n (total, exact)",
            outcome="IDENTITY_PROVED")
        return self._result(request,"FAIL",None,
            "polynomial normal forms differ: identity refuted as stated; "
            "no assignment witness is claimed",outcome="IDENTITY_REFUTED")
class RationalClaimChecker(Checker):
    """Scope is explicit: claim.scope='instance' (default for legacy
    claims, labelled INSTANCE_*) checks one exact assignment in Q^n;
    scope='universal' is UNSUPPORTED here (one binding proves no
    universal). Undefined instances (division by zero) are INCONCLUSIVE,
    never a counterexample."""
    name="rational_claim"; version="3"; evidence_class="exact_rational_claim"
    @property
    def config(self): return {"semantics":{
        "domain":"Q^n exact assignment","scope":"instance only",
        "grammar":"+,-,*,/ (defined instances only), integer power |e|<=64",
        "definedness":"division by zero is undefined -> INCONCLUSIVE"}}
    def check(self,request):
        bad=self._check_identity(request)
        if bad: return bad
        claim=request.claim; w=request.witness
        if claim.get("kind")!="rational_claim" or not claim.get("statement"):
            return self._result(request,"INCONCLUSIVE","MALFORMED_WITNESS","claim kind/statement")
        scope=claim.get("scope","instance")
        if scope!="instance":
            return self._result(request,"INCONCLUSIVE",None,
                f"scope {scope!r} unsupported: one exact binding does not "
                "prove a universal claim",outcome="UNSUPPORTED")
        if not w or w.get("kind")!="rational_claim" or not isinstance(w.get("bindings"),dict):
            return self._result(request,"INCONCLUSIVE","MALFORMED_WITNESS","witness bindings missing")
        if "statement" in w and _norm_stmt(w["statement"])!=claim["statement"]:
            return self._result(request,"FAIL","INVALID_WITNESS","witness for unrelated claim")
        try:
            tree=ast.parse(claim["statement"],mode="eval")
            names={n.id for n in ast.walk(tree) if isinstance(n,ast.Name)}
            if set(w["bindings"])!=names:
                return self._result(request,"FAIL","INVALID_WITNESS",
                    f"binding names {sorted(w['bindings'])} != claim names {sorted(names)}")
            bindings={}
            for k,v in w["bindings"].items():
                if type(v) is int: bindings[k]=Fraction(v)
                elif isinstance(v,str): bindings[k]=parse_rational_literal(v)
                else: raise Refusal("WITNESS_LITERAL",f"binding {k} not exact rational")
            stmt=claim["statement"]
            if bindings:
                stmt=stmt+" with "+", ".join(f"{k}={bindings[k].numerator}/{bindings[k].denominator}"
                                              for k in sorted(bindings))
            ok=check_rational_claim(stmt)
        except Refusal as e:
            if e.code=="WITNESS_DIV_ZERO":
                return self._result(request,"INCONCLUSIVE",None,
                    "undefined at witness bindings (division by zero); "
                    "neither instance proof nor counterexample",
                    outcome="UNSUPPORTED")
            return self._result(request,"INCONCLUSIVE","MALFORMED_WITNESS",f"{e.code}: {e.message}")
        if ok: return self._result(request,"PASS",None,
            "exact rational evaluation true at this instance only",
            outcome="INSTANCE_CHECKED")
        return self._result(request,"FAIL","VALID_COUNTEREXAMPLE",
            "exact rational evaluation false at witness bindings in Q^n: "
            "counterexample to the universal reading, instance refuted",
            outcome="COUNTEREXAMPLE_CHECKED")
class AlgebraicChecker(Checker):
    name="algebraic"; version="2"; evidence_class="exact_algebraic"
    def check(self,request):
        bad=self._check_identity(request)
        if bad: return bad
        claim=request.claim; w=request.witness
        if claim.get("kind")!="algebraic":
            return self._result(request,"INCONCLUSIVE","MALFORMED_WITNESS","claim kind")
        if not w or w.get("kind")!="algebraic":
            return self._result(request,"INCONCLUSIVE","MALFORMED_WITNESS","witness missing")
        if canonical({k:w.get(k) for k in ("a","b")})!=canonical({k:claim.get(k) for k in ("a","b")}):
            return self._result(request,"FAIL","INVALID_WITNESS",
                                "witness element substituted/unrelated to claim element")
        try:
            a=parse_rational_literal(str(claim["a"])); b=parse_rational_literal(str(claim["b"]))
            r=AlgebraicVerifier().verify(a,b,claim.get("d"),claim.get("coeffs"))
        except (Refusal,KeyError,TypeError) as e:
            return self._result(request,"INCONCLUSIVE","MALFORMED_WITNESS",str(e))
        if r.verdict=="PASS": return self._result(request,"PASS",None,r.detail,
                                                   outcome="CLAIM_CHECKED")
        if r.verdict=="FAIL":
            return self._result(request,"FAIL","VALID_COUNTEREXAMPLE",r.detail,
                                outcome="COUNTEREXAMPLE_CHECKED")
        return self._result(request,"INCONCLUSIVE","MALFORMED_WITNESS",r.detail)
class CrucibleChecker(Checker):
    name="crucible"; version="2"; evidence_class="crucible_harness"
    def __init__(self,crucible_path,timeout=60):
        self.crucible_path=str(crucible_path); self.timeout=timeout
    @property
    def config(self): return {"crucible_path":self.crucible_path,"timeout":self.timeout}
    def check(self,request):
        bad=self._check_identity(request)
        if bad: return bad
        claim=request.claim; w=request.witness
        if claim.get("kind")!="crucible" or not claim.get("candidate_sha256"):
            return self._result(request,"INCONCLUSIVE","MALFORMED_WITNESS",
                                "claim must bind candidate_sha256")
        if not w or w.get("kind")!="crucible" or not w.get("candidate_path"):
            return self._result(request,"INCONCLUSIVE","MALFORMED_WITNESS","witness missing")
        p=Path(w["candidate_path"])
        if not p.is_file() or not Path(self.crucible_path).is_file():
            return self._result(request,"INCONCLUSIVE","CHECKER_FAILURE","candidate/crucible missing")
        digest=hashlib.sha256(p.read_bytes()).hexdigest()
        if digest!=claim["candidate_sha256"]:
            return self._result(request,"FAIL","INVALID_WITNESS",
                                "candidate bytes substituted: sha256 mismatch")
        r=CrucibleVerifier(self.crucible_path,self.timeout).verify(str(p))
        if r.verdict=="PASS": return self._result(request,"PASS",None,r.detail,
                                                   outcome="CLAIM_CHECKED")
        if r.verdict=="FAIL":
            return self._result(request,"FAIL","VALID_COUNTEREXAMPLE",r.detail,
                                outcome="COUNTEREXAMPLE_CHECKED")
        return self._result(request,"INCONCLUSIVE","CHECKER_FAILURE",r.detail)
class LeanChecker(Checker):
    """Host-spec Lean check, kernel-level type comparison.
    The expected type is specified independently by the host (claim
    .statement); the witness may contain exactly one theorem/lemma and
    no def/notation/abbrev/instance/section commands that could change
    elaboration. Comparison is of elaborated types: #check @decl in the
    witness run vs #check @__host_expected for an axiom of the expected
    type in a separate host-only run (textual statement match is only a
    pre-filter). Toolchain version must equal expected_toolchain
    (default: repo pin leanprover/lean4:v4.35.0) or INCONCLUSIVE.
    Axiom policy is host-approved set only. Resource limits: timeout,
    source size cap, scrubbed-env tempdir, no unapproved imports.
    Subprocess isolation, not a sandbox proof. Synthetic stub binaries
    are plumbing fixtures, separated by execution_origin in tests."""
    name="lean_replay"; version="3"; evidence_class="lean_replay_axiom_audited"
    def __init__(self,lean_binary=None,approved_axioms=("propext","Quot.sound"),
                 allowed_imports=(),timeout=120,expected_toolchain="4.35.0",
                 max_source_bytes=200000):
        self.lean=lean_binary or shutil.which("lean")
        self.approved_axioms=tuple(sorted(approved_axioms))
        self.allowed_imports=tuple(sorted(allowed_imports)); self.timeout=timeout
        self.expected_toolchain=expected_toolchain
        self.max_source_bytes=max_source_bytes
    @property
    def config(self):
        return {"lean_binary":self.lean,"approved_axioms":list(self.approved_axioms),
                "allowed_imports":list(self.allowed_imports),"timeout":self.timeout,
                "expected_toolchain":self.expected_toolchain,
                "max_source_bytes":self.max_source_bytes,
                "type_comparison":"elaborated #check type vs host expected type",
                "isolation":"tempdir_scrubbed_env_no_unapproved_imports"}
    def _run(self,source,env,td,filename):
        f=Path(td)/filename; f.write_text(source,encoding="utf-8")
        return subprocess.run([self.lean,str(f)],capture_output=True,text=True,
                              timeout=self.timeout,env=env,cwd=td)
    @staticmethod
    def _checked_type(out,name):
        # "#check @foo" prints "foo : <type>" possibly wrapped
        m=re.search(rf"(?m)^{re.escape(name)}\s*:\s*(.+?)(?=\n\S|\Z)",out,re.S)
        if not m: return None
        return re.sub(r"\s+"," ",m.group(1)).strip()
    def check(self,request):
        bad=self._check_identity(request)
        if bad: return bad
        claim=request.claim; w=request.witness
        if claim.get("kind")!="lean" or not claim.get("declaration") or not claim.get("statement"):
            return self._result(request,"INCONCLUSIVE","MALFORMED_WITNESS",
                                "claim needs declaration+statement host spec")
        if "approved_axioms" in claim and sorted(claim["approved_axioms"])!=list(self.approved_axioms):
            return self._result(request,"FAIL","INVALID_WITNESS",
                                "claim tries to widen host-approved axiom set")
        if not w or w.get("kind")!="lean" or not isinstance(w.get("source"),str):
            return self._result(request,"INCONCLUSIVE","MALFORMED_WITNESS","witness source missing")
        source=w["source"]
        if len(source.encode())>self.max_source_bytes:
            return self._result(request,"INCONCLUSIVE",None,
                f"source exceeds {self.max_source_bytes} byte resource limit",
                outcome="UNSUPPORTED")
        if not source.strip() or all(not l.strip() or l.strip().startswith("--")
                                     for l in source.splitlines()):
            return self._result(request,"FAIL","MALFORMED_WITNESS","empty/comment-only source")
        if re.search(r"\b(sorry|admit)\b",source) or re.search(r"(?m)^\s*axiom\b",source):
            return self._result(request,"FAIL","INVALID_WITNESS","sorry/admit/axiom in source")
        if re.search(r"(?m)^\s*#(eval|check|print|reduce)\b",source):
            return self._result(request,"FAIL","INVALID_WITNESS",
                                "host commands forbidden in witness source")
        if re.search(r"(?m)^\s*(def|abbrev|instance|notation|macro|syntax|"
                     r"section|namespace|variable|open|set_option|attribute|"
                     r"structure|class|inductive|universe)\b",source):
            return self._result(request,"FAIL","INVALID_WITNESS",
                "elaboration-changing commands forbidden in witness source "
                "(def/notation/namespace/...): type must elaborate under "
                "host terms only")
        imports=re.findall(r"(?m)^\s*import\s+([\w.]+)\s*$",source)
        if not set(imports)<=set(self.allowed_imports):
            return self._result(request,"FAIL","INVALID_WITNESS",
                                f"unapproved imports {sorted(set(imports)-set(self.allowed_imports))}")
        decls=re.findall(r"(?m)^\s*(?:theorem|lemma)\s+([\w.']+)\s*:\s*(.+?)\s*:=",source,re.S)
        if len(decls)!=1:
            return self._result(request,"FAIL","MALFORMED_WITNESS",
                                f"expected exactly one declaration, found {len(decls)}")
        name,stmt=decls[0]
        if name!=claim["declaration"]:
            return self._result(request,"FAIL","INVALID_WITNESS",
                                f"declaration {name} != expected {claim['declaration']}")
        if _norm_stmt(stmt)!=_norm_stmt(claim["statement"]):
            return self._result(request,"FAIL","INVALID_WITNESS",
                                "statement text does not correspond to host spec")
        if not self.lean:
            return self._result(request,"INCONCLUSIVE","CHECKER_FAILURE",
                                "lean binary absent; NOT_RUN")
        env={"PATH":os.environ.get("PATH",""),"HOME":tempfile.gettempdir()}
        try:
            ver=subprocess.run([self.lean,"--version"],capture_output=True,text=True,
                               timeout=30,env=env)
            toolchain=(ver.stdout or ver.stderr or "").strip().splitlines()
            toolchain=toolchain[0] if toolchain else "unknown"
            mver=re.search(r"version ([0-9]+\.[0-9]+\.[0-9]+)",toolchain)
            actual=mver.group(1) if mver else None
            if self.expected_toolchain and actual!=self.expected_toolchain:
                return self._result(request,"INCONCLUSIVE","CHECKER_FAILURE",
                    f"toolchain mismatch: expected {self.expected_toolchain} "
                    f"(repo pin), binary reports {actual or toolchain!r}; NOT_RUN")
            with tempfile.TemporaryDirectory(prefix="omega-lean-") as td:
                env["HOME"]=td
                r=self._run(source.rstrip()+"\n#check @"+name+
                            "\n#print axioms "+name+"\n",env,td,"Witness.lean")
                host_src=("axiom __host_expected : ("+claim["statement"]+")\n"
                          "#check @__host_expected\n")
                h=self._run(host_src,env,td,"HostExpected.lean")
        except subprocess.TimeoutExpired:
            return self._result(request,"INCONCLUSIVE","CHECKER_FAILURE","lean timeout")
        except OSError as e:
            return self._result(request,"INCONCLUSIVE","CHECKER_FAILURE",
                                f"lean binary unavailable ({e}); NOT_RUN")
        out=(r.stdout or "")+(r.stderr or "")
        detail=f"toolchain={toolchain} exit={r.returncode}"
        if "sorryAx" in out:
            return self._result(request,"FAIL","INVALID_WITNESS",detail+" sorryAx in audit")
        if r.returncode!=0:
            return self._result(request,"FAIL","INVALID_WITNESS",
                                detail+" "+out.strip()[-300:])
        if h.returncode!=0:
            return self._result(request,"INCONCLUSIVE","CHECKER_FAILURE",
                detail+" host expected type does not elaborate: "+
                ((h.stdout or "")+(h.stderr or "")).strip()[-200:])
        m=re.search(r"depends on axioms:\s*\[([^\]]*)\]",out)
        if "does not depend on any axioms" in out:
            axioms=[]
        elif m:
            axioms=[a.strip() for a in m.group(1).split(",") if a.strip()]
        else:
            return self._result(request,"INCONCLUSIVE","CHECKER_FAILURE",
                                detail+" axiom audit missing from output; NOT_RUN audit")
        unapproved=[a for a in axioms if a not in self.approved_axioms]
        if unapproved:
            return self._result(request,"FAIL","INVALID_WITNESS",
                detail+f" unapproved axioms {unapproved} (policy {list(self.approved_axioms)})")
        got=self._checked_type(out,name)
        want=self._checked_type((h.stdout or "")+(h.stderr or ""),"__host_expected")
        if got is None or want is None:
            return self._result(request,"INCONCLUSIVE","CHECKER_FAILURE",
                                detail+" elaborated type unavailable; NOT_RUN audit")
        if got!=want:
            return self._result(request,"FAIL","INVALID_WITNESS",
                detail+f" elaborated type mismatch: witness {got!r} != "
                       f"host expected {want!r}")
        return self._result(request,"PASS",None,
            detail+f" elaborated_type={got!r} axioms={axioms}",
            outcome="CLAIM_CHECKED")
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
    """Legacy file entry; without host declaration+statement spec it is
    INCONCLUSIVE — unrestricted generated source is never just run."""
    name="lean_replay"
    def __init__(self, lean_binary=None, timeout=120, approved_axioms=("propext","Quot.sound"),
                 expected_toolchain="4.35.0"):
        self.lean=lean_binary or shutil.which("lean"); self.timeout=timeout
        self.approved_axioms=approved_axioms
        self.expected_toolchain=expected_toolchain
    def verify(self, path, expected_declaration=None, expected_statement=None):
        p=Path(path)
        if not p.is_file(): return VerifierResult("INCONCLUSIVE","lean_replay","missing file")
        if not expected_declaration or not expected_statement:
            return VerifierResult("INCONCLUSIVE","lean_replay",
                "no host declaration/statement spec; unrestricted source not run")
        checker=LeanChecker(self.lean,self.approved_axioms,(),self.timeout,
                            expected_toolchain=self.expected_toolchain)
        req=checker.request("lean-file",{"kind":"lean","declaration":expected_declaration,
            "statement":expected_statement},
            {"kind":"lean","source":p.read_text(encoding="utf-8",errors="replace")})
        r=checker.check(req)
        return VerifierResult(r.verdict,r.evidence_class,r.detail)
class VerifierRegistry:
    """Host-selected checkers by name; duplicate/unknown refused."""
    def __init__(self): self._v={}
    def register(self, verifier):
        if verifier.name in self._v: raise Refusal("DUPLICATE_VERIFIER",verifier.name)
        self._v[verifier.name]=verifier; return verifier
    def get(self,name):
        if name not in self._v: raise Refusal("UNKNOWN_VERIFIER",name)
        return self._v[name]
    def names(self): return sorted(self._v)

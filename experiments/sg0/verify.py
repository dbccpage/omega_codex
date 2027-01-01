"""Host-side checks of model-supplied claims: finite structures, Lean kernel, rational cochains.

Nothing a model writes is run as Python or shell. ``fin``/``all`` go through a small formula
parser, ``ddc`` through the repository's exact cochain code, and ``lean`` through the pinned Lean
after a token filter, with no environment secrets and with memory and time limits.
AuthorityEffect: None. A pass covers the formal statement only, not the prose beside it.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from itertools import chain, product
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
DDC_DIR = REPO / "atlas/ANA-008-DDC/code/ddc"
PRIME_DIR = REPO / "atlas/ANA-009-PRIME-ALGOS/code"
LEAN_TOOLCHAIN = "leanprover--lean4---v4.35.0"  # fm/lean/lean-toolchain
MAX_STRUCTURES, LEAN_SECONDS, LEAN_MB = 200_000, 60, 2048
MAX_FORMULA_STEPS = 2_000_000

for _d in (DDC_DIR, PRIME_DIR):
    if str(_d) not in sys.path:
        sys.path.append(str(_d))
import automaton  # noqa: E402  (atlas/ANA-008-DDC)
import cochain  # noqa: E402  (atlas/ANA-008-DDC)


class CheckError(ValueError):
    """The check itself is malformed or refused; it says nothing about the claim."""


# --- finite structures ----------------------------------------------------------------

_TOK = re.compile(r"\s*(<->|->|!=|[A-Za-z_][A-Za-z_0-9']*|[().,=#])")
_UNICODE = {"∀": " all ", "∃": " ex ", "¬": " not ", "∧": " and ", "∨": " or ", "→": "->", "↔": "<->", "≠": "!="}
_WORDS = {"all", "ex", "not", "and", "or"}


class Formula:
    """Recursive-descent parse of one closed first-order formula into a closure."""

    def __init__(self, text: str, sig: dict):
        if not isinstance(text, str) or len(text) > 600:
            raise CheckError("formula must be text of at most 600 characters")
        for k, v in _UNICODE.items():
            text = text.replace(k, v)
        self.toks, pos = [], 0
        text = text.rstrip()
        while pos < len(text):
            m = _TOK.match(text, pos)
            if not m:
                raise CheckError(f"formula: cannot read {text[pos:pos + 12]!r}")
            self.toks.append(m.group(1))
            pos = m.end()
        self.i, self.sig, self.depth = 0, sig, 0
        self.run = self._iff(())
        if self.i != len(self.toks):
            raise CheckError(f"formula: unexpected {self.toks[self.i]!r}")

    def _peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def _take(self, want=None):
        tok = self._peek()
        if tok is None or (want and tok != want):
            raise CheckError(f"formula: expected {want or 'more'}, found {tok!r}")
        self.i += 1
        return tok

    def _iff(self, scope):
        a = self._imp(scope)
        while self._peek() == "<->":
            self._take()
            a = (lambda p, q: lambda s, e: p(s, e) == q(s, e))(a, self._imp(scope))
        return a

    def _imp(self, scope):
        a = self._or(scope)
        if self._peek() == "->":
            self._take()
            b = self._imp(scope)
            return lambda s, e: (not a(s, e)) or b(s, e)
        return a

    def _or(self, scope):
        parts = [self._and(scope)]
        while self._peek() == "or":
            self._take()
            parts.append(self._and(scope))
        return parts[0] if len(parts) == 1 else lambda s, e: any(p(s, e) for p in parts)

    def _and(self, scope):
        parts = [self._un(scope)]
        while self._peek() == "and":
            self._take()
            parts.append(self._un(scope))
        return parts[0] if len(parts) == 1 else lambda s, e: all(p(s, e) for p in parts)

    def _un(self, scope):
        self.depth += 1
        if self.depth > 200:
            raise CheckError("formula: too deep")
        tok = self._peek()
        if tok == "not":
            self._take()
            a = self._un(scope)
            return lambda s, e: not a(s, e)
        if tok in ("all", "ex"):
            self._take()
            names = []
            while self._peek() not in (".", None):
                if self._peek() == ",":
                    self._take()
                    continue
                name = self._take()
                if not name[0].isalpha() or name in _WORDS:
                    raise CheckError(f"formula: bad variable {name!r}")
                names.append(name)
            self._take(".")
            if not names:
                raise CheckError("formula: quantifier without a variable")
            if len(scope) + len(names) > 6:
                raise CheckError("formula: at most 6 nested variables")
            body, quant = self._iff(scope + tuple(names)), all if tok == "all" else any
            def run(s, e, names=names):
                def evaluate(vals):
                    budget = s["_budget"]
                    budget[0] -= 1
                    if budget[0] < 0:
                        raise CheckError("REFUSED_BUDGET_EXHAUSTED: formula evaluation")
                    return body(s, {**e, **dict(zip(names, vals))})
                return quant(evaluate(vals) for vals in product(range(s["n"]), repeat=len(names)))
            return run
        if tok == "(":
            self._take()
            a = self._iff(scope)
            self._take(")")
            return a
        return self._atom(scope)

    def _atom(self, scope):
        if self.toks[self.i + 1:self.i + 2] == ["("] and self._peek() in chain(self.sig["rel"], self.sig["pred"]):
            name = self._take()
            args = self._args(scope)
            kind, arity = ("rel", 2) if name in self.sig["rel"] else ("pred", 1)
            if len(args) != arity:
                raise CheckError(f"formula: {name} takes {arity} argument(s)")
            if kind == "rel":
                a, b = args
                return lambda s, e: (a(s, e), b(s, e)) in s["rel"][name]
            a = args[0]
            return lambda s, e: a(s, e) in s["pred"][name]
        a = self._term(scope)
        op = self._take()
        if op == "#" and "#" in self.sig["rel"]:
            b = self._term(scope)
            return lambda s, e: (a(s, e), b(s, e)) in s["rel"]["#"]
        if op not in ("=", "!="):
            raise CheckError(f"formula: expected = or !=, found {op!r}")
        b = self._term(scope)
        return (lambda s, e: a(s, e) == b(s, e)) if op == "=" else (lambda s, e: a(s, e) != b(s, e))

    def _args(self, scope):
        self._take("(")
        args = [self._term(scope)]
        while self._peek() == ",":
            self._take()
            args.append(self._term(scope))
        self._take(")")
        return args

    def _term(self, scope):
        name = self._take()
        if name in self.sig["map"]:
            args = self._args(scope)
            if len(args) != 1:
                raise CheckError(f"formula: {name} takes 1 argument")
            a = args[0]
            return lambda s, e: s["map"][name][a(s, e)]
        if name in scope:
            return lambda s, e: e[name]
        if name in self.sig["const"]:
            return lambda s, e: s["const"][name]
        raise CheckError(f"formula: unknown symbol {name!r}")


def _payload(text, allowed):
    try:
        data = json.loads(text)
    except ValueError as e:
        raise CheckError(f"payload is not JSON: {e}") from None
    if not isinstance(data, dict) or set(data) - allowed:
        raise CheckError(f"payload must be an object with keys among {sorted(allowed)}")
    return data


def _formulas(items, sig):
    if not isinstance(items, list) or len(items) > 12:
        raise CheckError("formula lists hold at most 12 entries")
    return [Formula(t, sig) for t in items]


def structure(d: dict) -> dict:
    n = d.get("n")
    if type(n) is not int or not 1 <= n <= 8:
        raise CheckError("n must be an integer from 1 to 8")
    def point(x):
        if type(x) is not int or not 0 <= x < n:
            raise CheckError(f"{x!r} is not a point of 0..{n - 1}")
        return x
    try:
        s = {"n": n,
             "rel": {k: {(point(a), point(b)) for a, b in v} for k, v in d.get("rel", {}).items()},
             "pred": {k: {point(a) for a in v} for k, v in d.get("pred", {}).items()},
             "map": {k: [point(a) for a in v] for k, v in d.get("map", {}).items()},
             "const": {k: point(v) for k, v in d.get("const", {}).items()}}
    except (TypeError, ValueError, AttributeError) as e:
        raise CheckError(f"malformed structure: {e}") from None
    if any(len(v) != n for v in s["map"].values()):
        raise CheckError("each map needs exactly n values")
    return s


def check_fin(text: str) -> dict:
    d = _payload(text, {"n", "rel", "pred", "map", "const", "hold", "fail"})
    s = structure(d)
    s["_budget"] = [MAX_FORMULA_STEPS]
    hold, fail = _formulas(d.get("hold", []), s), _formulas(d.get("fail", []), s)
    if not hold and not fail:
        raise CheckError("nothing to check: give hold or fail")
    wrong = [f"hold[{i}] is false" for i, f in enumerate(hold) if not f.run(s, {})]
    wrong += [f"fail[{i}] is true" for i, f in enumerate(fail) if f.run(s, {})]
    return {"pass": not wrong, "scope": f"this structure, n={s['n']}", "detail": "; ".join(wrong) or "all formulas as stated",
            "counterexample": bool(fail) and not wrong}


def check_all(text: str) -> dict:
    d = _payload(text, {"n", "rel", "pred", "map", "const", "hyp", "goal"})
    n = d.get("n")
    if type(n) is not int or not 1 <= n <= 3:
        raise CheckError("n must be 1, 2 or 3")
    sig = {k: d.get(k, []) for k in ("rel", "pred", "map", "const")}
    if any(not isinstance(v, list) or any(not isinstance(x, str) for x in v) for v in sig.values()):
        raise CheckError("rel, pred, map and const are lists of names")
    names = [x for values in sig.values() for x in values]
    if len(set(names)) != len(names):
        raise CheckError("signature names must be distinct across all kinds")
    hyp, goal = _formulas(d.get("hyp", []), sig), Formula(d.get("goal"), sig)
    r, p, f, c = (len(sig[k]) for k in ("rel", "pred", "map", "const"))
    total = sum(2 ** (k * k * r + k * p) * k ** (k * f + c) for k in range(1, n + 1)) if r + p + f + c <= 12 else MAX_STRUCTURES + 1
    if total > MAX_STRUCTURES:
        raise CheckError(f"REFUSED_BUDGET_EXHAUSTED: more than {MAX_STRUCTURES} structures")
    met, budget = 0, [MAX_FORMULA_STEPS]
    for k in range(1, n + 1):
        pairs, pts = list(product(range(k), repeat=2)), range(k)
        rels = [frozenset(q for q, b in zip(pairs, bits) if b) for bits in product((0, 1), repeat=k * k)] if r else []
        preds = [frozenset(q for q, b in zip(pts, bits) if b) for bits in product((0, 1), repeat=k)] if p else []
        maps = list(product(pts, repeat=k)) if f else []
        for choice in product(*[rels] * r, *[preds] * p, *[maps] * f, *[pts] * c):
            s = {"n": k, "_budget": budget, "rel": dict(zip(sig["rel"], choice)), "pred": dict(zip(sig["pred"], choice[r:])),
                 "map": dict(zip(sig["map"], choice[r + p:])), "const": dict(zip(sig["const"], choice[r + p + f:]))}
            if all(h.run(s, {}) for h in hyp):
                met += 1
                if not goal.run(s, {}):
                    cm = {"n": k, "rel": {a: sorted(map(list, v)) for a, v in s["rel"].items()},
                          "pred": {a: sorted(v) for a, v in s["pred"].items()},
                          "map": {a: list(v) for a, v in s["map"].items()}, "const": s["const"]}
                    return {"pass": False, "scope": f"sizes 1..{n}", "detail": "countermodel " + json.dumps(cm)}
    if not met:
        raise CheckError("vacuous: no structure meets the hypotheses")
    return {"pass": True, "scope": f"sizes 1..{n} only, classical", "detail": f"{met} of {total} structures meet hyp; goal true in each"}


# --- Lean ------------------------------------------------------------------------------

LEAN_PRELUDE = """\
set_option autoImplicit false
universe u v w
structure IsApart {X : Type u} (r : X → X → Prop) : Prop where
  irrefl : ∀ x, ¬ r x x
  symm : ∀ x y, r x y → r y x
  cotrans : ∀ x y, r x y → ∀ z, r x z ∨ r z y
def IsTight {X : Type u} (r : X → X → Prop) : Prop :=
  ∀ x y, ¬ r x y → x = y
"""
# Anything that could run code, read files, change syntax or skip the kernel.
_LEAN_DENY = re.compile(
    r"#|@\[|%|`|\\|«|sorry|admit|axiom|native|unsafe|partial|import|open|export|elab|eval|macro|syntax|notation|infix|"
    r"prefix|postfix|attribute|instance|initialize|extern|implemented|include|set_option|namespace|section|private|"
    r"run_|\bIO\b|\bLean\b|System|Meta|Elab|Tactic|unfold_let|opaque|constant|deriving|dbg|trace|panic|csimp|reduceBool|"
    r"ofReduce|\bend\b|\blocal\b|\bscoped\b|\bmutual\b|\bexact\?|\bapply\?", re.I)
_LEAN_DECL = re.compile(r"^(theorem|def)\s+([A-Za-z_][A-Za-z0-9_']*)", re.M)
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def lean_binary() -> Path:
    exe = Path.home() / ".elan/toolchains" / LEAN_TOOLCHAIN / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    if not exe.is_file():
        raise CheckError(f"Lean toolchain {LEAN_TOOLCHAIN} is not installed")
    return exe


def isolated_lean_command(tmp):
    exe = lean_binary()
    bwrap = shutil.which("bwrap")
    if sys.platform != "linux" or not bwrap:
        raise CheckError("Lean isolation unavailable: use a Linux bubblewrap environment; no unsandboxed fallback")
    toolchain = exe.parent.parent.resolve()
    cmd = [bwrap, "--unshare-all", "--die-with-parent", "--new-session",
           "--ro-bind", str(toolchain), "/toolchain", "--bind", str(tmp), "/work",
           "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp", "--chdir", "/work"]
    for folder in ("/usr", "/lib", "/lib64", "/bin"):
        if Path(folder).exists():
            cmd += ["--ro-bind", folder, folder]
    return cmd + ["/toolchain/bin/lean", "-M", str(LEAN_MB), "Claim.lean"]


def check_lean(text: str) -> dict:
    hit = _LEAN_DENY.search(text)
    if hit:
        raise CheckError(f"Lean text refused: {hit.group(0)!r} is not allowed")
    decls = _LEAN_DECL.findall(text)
    tops = [l for l in text.split("\n") if l and not l[0].isspace() and not l.startswith(("--", "|"))]
    if not decls or any(not _LEAN_DECL.match(l) for l in tops if not l.startswith((")", "where"))):
        raise CheckError("Lean text must be theorem/def declarations starting in column 0, continuation lines indented")
    theorems = [name for kind, name in decls if kind == "theorem"]
    if not theorems:
        raise CheckError("Lean text proves no theorem")
    source = LEAN_PRELUDE + text + "\n" + "".join(f"#print axioms {t}\n" for t in theorems)
    env = {k: os.environ[k] for k in ("SYSTEMROOT", "TEMP", "TMP") if k in os.environ}
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Claim.lean"
        path.write_text(source, encoding="utf-8", newline="\n")
        try:
            p = subprocess.run(isolated_lean_command(tmp), cwd=tmp, env=env,
                               capture_output=True, timeout=LEAN_SECONDS, stdin=subprocess.DEVNULL)
        except subprocess.TimeoutExpired:
            raise CheckError(f"Lean exceeded {LEAN_SECONDS} s") from None
    out = (p.stdout + p.stderr).decode("utf-8", "replace")
    if p.returncode and out.startswith("bwrap:"):
        raise CheckError("Lean isolation failed; no unsandboxed fallback")
    if p.returncode or "error" in out:
        first = next((l for l in out.split("\n") if "error" in l), out[:200])
        return {"pass": False, "scope": "Lean kernel", "detail": "not proved: " + " ".join(first.split())[:240]}
    used, clean = set(), 0
    for t in theorems:
        if f"'{t}' does not depend on any axioms" in out:
            clean += 1
        m = re.search(rf"'{re.escape(t)}' depends on axioms: \[([^\]]*)\]", out)
        if m:
            clean += 1
            used |= {a.strip() for a in m.group(1).split(",")}
    if clean != len(theorems) or used - STANDARD_AXIOMS:
        return {"pass": False, "scope": "Lean kernel", "detail": f"axioms not accepted: {sorted(used)}"}
    return {"pass": True, "scope": "Lean kernel, the formal statement", "detail": "axioms: " + (", ".join(sorted(used)) or "none")}


# --- DDC -------------------------------------------------------------------------------

def _complex(text):
    d = _payload(text, {"v", "e", "f", "x"})
    try:
        if len(d["v"]) > 12 or len(d["e"]) > 16:
            raise CheckError("at most 12 vertices and 16 edges")
        cx = cochain.Complex(tuple(d["v"]), tuple(map(tuple, d["e"])), tuple(tuple(map(tuple, f)) for f in d.get("f", [])))
        return cx, tuple(Fraction(v) if type(v) in (int, str) else cochain.exact(v) for v in d["x"])
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as e:
        raise CheckError(f"not a rational cochain: {type(e).__name__}: {e}") from None


def check_ddc(text: str) -> dict:
    cx, x = _complex(text)
    try:
        state = automaton.measure(cx, x, "L0")
    except ValueError as e:
        raise CheckError(f"not a rational cochain: {e}") from None
    return {"pass": True, "scope": "this rational complex; d1 d0 = 0 checked",
            "detail": f"Phi1={state.phi} Gamma2={state.gamma} class={state.cls}"}


def ddc_step(letter: str, text: str) -> tuple[bool, str]:
    """Run one E or T move through the repository automaton on the declared cochain."""
    cx, x = _complex(text)
    before = automaton.measure(cx, x, "L0")
    after = automaton.measure(cx, [0] * len(x), "L0") if letter == "E" else before
    run = automaton.run_tape(before, [automaton.Step(letter, after)], carriers={"L0": cx})
    return run.lawful, "lawful" if run.lawful else ",".join(run.violations)


# --- entry point -----------------------------------------------------------------------

CHECKERS = {"fin": check_fin, "all": check_all, "lean": check_lean, "ddc": check_ddc}
IDENTITY = {"fin": "sg0/verify.py fin", "all": "sg0/verify.py all", "lean": "Lean 4.35.0 kernel", "ddc": "ANA-008-DDC automaton.measure"}


def run_check(kind: str, payload: str, *, allow_lean=True) -> dict:
    """One receipt. ``result`` is pass, fail or error; error means nothing was learned."""
    start = time.perf_counter()
    try:
        if kind == "lean" and not allow_lean:
            raise CheckError("Lean disabled in finite-only mode")
        got = CHECKERS[kind](payload)
        result = "pass" if got["pass"] else "fail"
    except CheckError as e:
        got, result = {"scope": "none", "detail": str(e)}, "error"
    except Exception as e:  # a checker defect must not read as a verdict on the claim
        got, result = {"scope": "none", "detail": f"checker defect {type(e).__name__}"}, "error"
    return {"kind": kind, "checker": IDENTITY[kind], "result": result, "scope": got["scope"], "detail": got["detail"][:400],
            "sha256": hashlib.sha256(f"{kind}\n{payload}".encode()).hexdigest(), "payload": payload,
            "seconds": round(time.perf_counter() - start, 3), "counterexample": got.get("counterexample", False)}


SELF_TEST = (
    ("fin", '{"n":2,"rel":{"R":[[0,1]]},"hold":["all x. not R(x,x)"],"fail":["all x y. (R(x,y) -> R(y,x))"]}', "pass"),
    ("fin", '{"n":2,"rel":{"R":[[0,1]]},"hold":["all x y. (R(x,y) -> R(y,x))"]}', "fail"),
    ("all", '{"n":2,"rel":["R"],"hyp":["all x y. (R(x,y) -> R(y,x))","all x y z. (R(x,y) and R(y,z) -> R(x,z))"],"goal":"all x y. (R(x,y) -> R(x,x))"}', "pass"),
    ("all", '{"n":2,"rel":["R"],"hyp":["all x. R(x,x)"],"goal":"all x y. R(x,y)"}', "fail"),
    ("lean", "theorem t {X : Type u} {r : X → X → Prop} (h : IsApart r) (x : X) : ¬ r x x :=\n  h.irrefl x", "pass"),
    ("lean", "theorem t (p : Prop) : ¬¬p → p :=\n  fun h => h", "fail"),
    ("ddc", '{"v":["a","b","c"],"e":[["a","b"],["b","c"],["c","a"]],"x":["1","1","-2"]}', "pass"),
)


def self_test(require_lean=True) -> list[str]:
    """Each checker must accept a true case and refuse a false one before money is spent."""
    return [f"{k}: wanted {want}, got {got['result']} ({got['detail']})"
            for k, p, want in SELF_TEST if (require_lean or k != "lean") and (got := run_check(k, p))["result"] != want]


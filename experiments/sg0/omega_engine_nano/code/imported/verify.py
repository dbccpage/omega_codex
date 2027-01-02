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
from pathlib import Path

from ..finite import CheckError, _payload, check_all, check_fin, structure

REPO = Path(__file__).resolve().parents[5]
DDC_DIR = REPO / "atlas/ANA-008-DDC/code/ddc"
PRIME_DIR = REPO / "atlas/ANA-009-PRIME-ALGOS/code"
LEAN_TOOLCHAIN = "leanprover--lean4---v4.35.0"  # fm/lean/lean-toolchain
LEAN_SECONDS, LEAN_MB = 60, 2048

for _d in (DDC_DIR, PRIME_DIR):
    if str(_d) not in sys.path:
        sys.path.append(str(_d))
import automaton  # noqa: E402  (atlas/ANA-008-DDC)
import cochain  # noqa: E402  (atlas/ANA-008-DDC)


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

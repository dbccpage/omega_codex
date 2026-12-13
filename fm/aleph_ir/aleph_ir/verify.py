"""Lean verification harness for candidate declaration pairs (MUSE-IR-001 slice 4).

AuthorityEffect: None.  This module generates Lean checks, replays them in a
recorded environment, and classifies the *evidence actually obtained*.  It
never deletes, rewrites, or promotes a source declaration.

Method (generalising the pilot ``check.py`` / ``Bridge.lean`` / ``Checked.lean``):

1. Batch-compile ``Trial.lean`` with one single-line theorem per check attempt,
   so compiler errors attribute to exactly one attempt by line number.
2. Clean-recompile only the survivors in ``Checked.lean`` together with
   ``#print axioms`` for each.  Only this second compile is positive evidence.
3. Classify per pair from the first successful attempt (attempts run in the
   order supplied, so ``[rfl, separating]`` mirrors the pilot adjudication).

Classes: ``exact-structural`` (same body tree *and* ``rfl``),
``kernel-definitional`` (``rfl`` with different/unknown body trees),
``proved-propositional``, ``proved-logical-iff``, ``conditional``
(hypotheses recorded, not discharged), ``verified-separating-counterexample``,
and ``unresolved``.  A failed ``rfl`` is *unresolved*, never inequivalence:
only a replayed separating instance licenses a negative edge (spec section 4
production gate).  A survivor whose axiom audit contains ``sorryAx`` is
demoted to ``unresolved`` -- an admitted proof is not evidence.  Other axioms
(e.g. ``Classical.choice``, ``Quot.sound``, ``propext``) are recorded per
edge, exactly as used; an observed dependency does not prove necessity.

Toolchain: checks run under Lean 4.35.0 here, labelled ``toolchain-upgraded``
relative to the pilot's pinned 4.33.0.  The label and full version string are
recorded on every row; no cross-toolchain claim is made.

Rows are JSON objects carrying the ``checked_edge`` fields ``left``, ``right``,
``class``, ``proof``, ``owner``, ``axioms``, ``toolchain``, ``env_digest``
(plus attempt-level detail and aliases for the index relation).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

CLASSES = (
    "exact-structural",
    "kernel-definitional",
    "proved-propositional",
    "proved-logical-iff",
    "conditional",
    "verified-separating-counterexample",
    "unresolved",
)

CHECK_KINDS = ("rfl", "iff", "propositional", "conditional", "separating")

_KIND_TO_CLASS = {
    "iff": "proved-logical-iff",
    "propositional": "proved-propositional",
    "conditional": "conditional",
    "separating": "verified-separating-counterexample",
}

NAMESPACE = "AlephIRCheck"
DEFAULT_LEAN = os.path.expanduser(
    "~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean")
TOOLCHAIN_LABEL = "toolchain-upgraded"

# Lean keywords that may not appear as an unquoted name component.
_KEYWORDS = frozenset({
    "theorem", "def", "axiom", "import", "namespace", "end", "universe",
    "variable", "open", "section", "sorry", "admit", "example", "instance",
    "structure", "class", "inductive", "abbrev", "opaque", "private",
    "protected", "partial", "unsafe", "macro", "syntax", "elab", "where",
    "match", "fun", "let", "have", "show", "by", "do", "return", "if",
    "then", "else", "forall", "exists",
})

_IDENT = r"[A-Za-z_][A-Za-z0-9_']*"
_QUOTED = r"«[^»\s#;]+»"
_NAME_RE = re.compile(rf"(?:{_IDENT}|{_QUOTED})(?:\.(?:{_IDENT}|{_QUOTED}))*")
# Tokens that must never appear in a supplied statement / proof term / preamble.
_FORBIDDEN_TOKENS = re.compile(
    r"(?<![A-Za-z0-9_'.])(?:sorry|admit|native_decide|axiom)(?![A-Za-z0-9_'])")
_UNIVERSE_NAMES = ("u", "v", "w")


def validate_name(name, what="name"):
    """Reject unsafe declaration/module names (pilot-style, strengthened).

    Each dot-separated component is a plain identifier or a ``«quoted»``
    component (as in ``Aleph.«0.2.1.3.0.FiniteReportWidth»``); keywords,
    whitespace, and punctuation that could break out of the generated
    theorem line are refused.
    """
    if not isinstance(name, str) or not _NAME_RE.fullmatch(name):
        raise ValueError(f"unsafe {what}: {name!r}")
    for comp in name.split("."):
        if comp in _KEYWORDS:
            raise ValueError(f"unsafe {what} (keyword component): {name!r}")
    return name


def _validate_code_fragment(text, what):
    """A statement/proof fragment: single line, no commands, no admissions."""
    if not isinstance(text, str) or not text.strip():
        raise ValueError(f"empty {what}")
    if "\n" in text or "\r" in text:
        raise ValueError(f"{what} must be a single line: {text!r}")
    if "#" in text or ";" in text:
        raise ValueError(f"{what} contains a command separator: {text!r}")
    if _FORBIDDEN_TOKENS.search(text):
        raise ValueError(f"{what} contains a forbidden token: {text!r}")
    return text.strip()


def universe_names(count):
    if not isinstance(count, int) or isinstance(count, bool) or not 0 <= count <= 8:
        raise ValueError(f"universe_count out of supported range 0..8: {count!r}")
    names = list(_UNIVERSE_NAMES[:count])
    names += [f"u{i}" for i in range(3, count)]
    return names


def explicit_ref(name, count):
    """``@Name`` or ``@Name.{u, v, w}`` -- explicit universe parameters."""
    validate_name(name)
    if count == 0:
        return "@" + name
    return "@" + name + ".{" + ", ".join(universe_names(count)) + "}"


@dataclass
class CheckSpec:
    """One attempted check for a pair.

    ``kind='rfl'`` needs nothing else.  Other kinds need an explicit
    single-line ``statement`` (a Lean Prop mentioning the pair) and a
    ``proof_term``; ``owner`` names the theorem that owns the evidence
    (defaults to the proof term when it is a plain name, else to the
    generated check theorem).  ``conditional`` additionally requires
    ``hypotheses``: the undischarged assumptions, recorded on the row.
    """
    kind: str = "rfl"
    statement: str | None = None
    proof_term: str | None = None
    owner: str | None = None
    hypotheses: tuple = ()

    @classmethod
    def from_dict(cls, d):
        if isinstance(d, str):
            return cls(kind=d)
        return cls(kind=d.get("kind", "rfl"), statement=d.get("statement"),
                   proof_term=d.get("proof_term"), owner=d.get("owner"),
                   hypotheses=tuple(d.get("hypotheses") or ()))


@dataclass
class CandidatePair:
    left: str
    right: str
    universe_count: int = 0
    left_universe_count: int | None = None
    right_universe_count: int | None = None
    same_body: bool | None = None  # extractor's body-tree verdict, if known
    checks: tuple = ()             # empty means a single rfl check

    @classmethod
    def from_dict(cls, d):
        checks = tuple(CheckSpec.from_dict(c) for c in d.get("checks") or ())
        if not checks and d.get("check"):
            checks = (CheckSpec.from_dict(d["check"]),)
        return cls(left=d["left"], right=d["right"],
                   universe_count=d.get("universe_count", 0),
                   left_universe_count=d.get("left_universe_count"),
                   right_universe_count=d.get("right_universe_count"),
                   same_body=d.get("same_body"), checks=checks)

    def check_specs(self):
        return self.checks or (CheckSpec(kind="rfl"),)

    def universe_counts(self):
        left = self.universe_count if self.left_universe_count is None \
            else self.left_universe_count
        right = self.universe_count if self.right_universe_count is None \
            else self.right_universe_count
        return left, right


@dataclass
class LeanEnv:
    """The recorded checking environment.  ``preamble`` is trusted caller
    Lean code placed after the imports (e.g. synthetic definitions); it is
    digested into ``env_digest`` and scanned for admissions."""
    lean_bin: str | None = None
    imports: tuple = ()
    lean_path: tuple = ()        # extra LEAN_PATH entries, prepended
    workdir: str | Path = "."
    preamble: str = ""
    timeout: float = 600.0

    def resolved_lean(self):
        if self.lean_bin:
            return self.lean_bin
        env = os.environ.get("ALEPH_IR_LEAN")
        if env:
            return env
        if Path(DEFAULT_LEAN).exists():
            return DEFAULT_LEAN
        found = shutil.which("lean")
        if not found:
            raise RuntimeError("no Lean binary found (set lean_bin/ALEPH_IR_LEAN)")
        return found

    def effective_lean_path(self):
        entries = [str(p) for p in self.lean_path]
        existing = os.environ.get("LEAN_PATH", "")
        if existing:
            entries += existing.split(os.pathsep)
        return entries

    def subprocess_env(self):
        env = dict(os.environ)
        entries = self.effective_lean_path()
        if entries:
            env["LEAN_PATH"] = os.pathsep.join(entries)
        return env


@dataclass
class VerifyResult:
    rows: list
    toolchain: str
    env_digest: str
    trial_log: str = ""
    checked_log: str = ""
    workdir: str = ""

    @property
    def counts(self):
        out = {c: 0 for c in CLASSES}
        for row in self.rows:
            out[row["class"]] += 1
        return out

    def to_json(self):
        return json.dumps(self.rows, indent=2, ensure_ascii=False) + "\n"


def _run_lean(env, args, cwd):
    return subprocess.run([env.resolved_lean(), *args], cwd=cwd,
                          env=env.subprocess_env(), stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True,
                          timeout=env.timeout)


def toolchain_string(env):
    proc = _run_lean(env, ["--version"], cwd=None)
    if proc.returncode != 0:
        raise RuntimeError(f"lean --version failed: {proc.stdout[:500]}")
    version = proc.stdout.strip().splitlines()[0]
    return f"{version} [{TOOLCHAIN_LABEL}]"


def _import_artifact_digests(env):
    """SHA-256 of each import's .olean on LEAN_PATH, when locatable.

    Binds the digest to the actual compiler artifacts replayed against;
    ``None`` when the artifact is not found (e.g. Init, resolved by Lean
    itself) -- recorded honestly rather than guessed.
    """
    digests = {}
    for module in env.imports:
        rel = module.replace("«", "").replace("»", "").replace(".", "/") + ".olean"
        found = None
        for entry in env.effective_lean_path():
            candidate = Path(entry) / rel
            if candidate.is_file():
                found = hashlib.sha256(candidate.read_bytes()).hexdigest()
                break
        digests[module] = found
    return digests


def compute_env_digest(env, toolchain):
    payload = {
        "toolchain": toolchain,
        "lean_bin": env.resolved_lean(),
        "imports": list(env.imports),
        "import_artifacts": _import_artifact_digests(env),
        "lean_path": env.effective_lean_path(),
        "preamble_sha256": hashlib.sha256(env.preamble.encode()).hexdigest(),
        "namespace": NAMESPACE,
    }
    canonical = json.dumps(payload, sort_keys=True, ensure_ascii=False)
    return hashlib.sha256(canonical.encode()).hexdigest(), payload


def _validate_pair(pair):
    validate_name(pair.left, "left name")
    validate_name(pair.right, "right name")
    left_u, right_u = pair.universe_counts()
    universe_names(left_u)
    universe_names(right_u)
    for spec in pair.check_specs():
        if spec.kind not in CHECK_KINDS:
            raise ValueError(f"unknown check kind: {spec.kind!r}")
        if spec.owner is not None:
            validate_name(spec.owner, "owner name")
        if spec.kind == "rfl":
            continue
        if spec.statement is None or spec.proof_term is None:
            raise ValueError(
                f"{spec.kind} check for {pair.left} / {pair.right} needs "
                "an explicit statement and proof_term")
        _validate_code_fragment(spec.statement, "statement")
        _validate_code_fragment(spec.proof_term, "proof_term")
        # The statement must actually be about this pair; an unrelated
        # proved proposition must not promote the edge.
        mentioned = [n for n in (pair.left, pair.right)
                     if re.search(r"(?<![A-Za-z0-9_'.])" + re.escape(n) +
                                  r"(?![A-Za-z0-9_'])", spec.statement)]
        if spec.kind in ("iff", "separating", "propositional") and len(mentioned) < 2:
            raise ValueError(
                f"{spec.kind} statement must mention both {pair.left} and "
                f"{pair.right}: {spec.statement!r}")
        if spec.kind == "conditional":
            if not spec.hypotheses:
                raise ValueError("conditional check needs recorded hypotheses")
            if not mentioned:
                raise ValueError(
                    "conditional statement must mention the pair: "
                    f"{spec.statement!r}")
            for hyp in spec.hypotheses:
                _validate_code_fragment(hyp, "hypothesis")


def _attempt_line(pair, spec, theorem_name):
    """The single-line generated theorem, or (None, reason) if not generable."""
    if spec.kind == "rfl":
        left_u, right_u = pair.universe_counts()
        if left_u != right_u:
            return None, (f"universe-count mismatch ({left_u} vs {right_u}); "
                          "no rfl check generated")
        return (f"theorem {theorem_name} : {explicit_ref(pair.left, left_u)}"
                f" = {explicit_ref(pair.right, right_u)} := rfl"), None
    return (f"theorem {theorem_name} : {spec.statement.strip()}"
            f" := {spec.proof_term.strip()}"), None


def _header(env):
    lines = [f"import {validate_name(m, 'import module')}" for m in env.imports]
    if env.preamble:
        if _FORBIDDEN_TOKENS.search(env.preamble):
            raise ValueError("preamble contains a forbidden token "
                             "(sorry/admit/native_decide/axiom)")
        lines.append(env.preamble.rstrip("\n"))
    max_u = 3  # pilot header declares u v w; extend only if a pair needs more
    lines.append(f"namespace {NAMESPACE}")
    lines.append("universe " + " ".join(universe_names(max_u)))
    return "\n".join(lines) + "\n", max_u


def _parse_axioms(log, theorem_names):
    """Map generated theorem name -> axiom list from #print axioms output."""
    axioms = {}
    pattern = re.compile(
        r"'(?P<name>[^']+)' (?:does not depend on any axioms|"
        r"depends on axioms: \[(?P<list>[^\]]*)\])", re.DOTALL)
    for match in pattern.finditer(log):
        name = match.group("name")
        raw = match.group("list")
        axioms[name] = [] if raw is None else [
            a.strip() for a in raw.replace("\n", " ").split(",") if a.strip()]
    missing = [n for n in theorem_names if f"{NAMESPACE}.{n}" not in axioms]
    if missing:
        raise RuntimeError(f"axiom audit missing for {missing}; log: {log[:500]}")
    return {n: axioms[f"{NAMESPACE}.{n}"] for n in theorem_names}


def verify_pairs(pairs, env=None, out_path=None):
    """Generate, batch-compile, clean-recompile, and classify candidate pairs.

    ``pairs``: iterable of ``CandidatePair`` or dicts.  Returns a
    ``VerifyResult`` whose rows match the ``checked_edge`` schema fields.
    Malformed candidates (unsafe names, missing statements) raise
    ``ValueError``; a broken environment (header/import failure, survivor
    failing the clean recompile) raises ``RuntimeError``.  A failed proof
    attempt is data, not an exception: the pair is ``unresolved``.
    """
    env = env or LeanEnv()
    pairs = [p if isinstance(p, CandidatePair) else CandidatePair.from_dict(p)
             for p in pairs]
    for pair in pairs:
        _validate_pair(pair)
    toolchain = toolchain_string(env)
    env_digest, env_payload = compute_env_digest(env, toolchain)
    workdir = Path(env.workdir)
    workdir.mkdir(parents=True, exist_ok=True)

    # Header universe declaration must cover every pair's explicit params.
    header, _ = _header(env)
    needed_u = max([3] + [max(p.universe_counts()) for p in pairs])
    if needed_u > 3:
        header = header.replace(
            "universe " + " ".join(universe_names(3)),
            "universe " + " ".join(universe_names(needed_u)))

    attempts = []  # dicts: pair_idx, spec, theorem, line_text, status, detail
    for pair_idx, pair in enumerate(pairs):
        for spec in pair.check_specs():
            theorem = f"check{len(attempts)}"
            line_text, reason = _attempt_line(pair, spec, theorem)
            attempts.append({
                "pair_idx": pair_idx, "spec": spec, "theorem": theorem,
                "line_text": line_text,
                "status": "not-generated" if line_text is None else "pending",
                "detail": reason or "",
            })

    generated = [a for a in attempts if a["line_text"] is not None]
    trial_log = ""
    if generated:
        trial_text = header + "".join(a["line_text"] + "\n" for a in generated) \
            + f"end {NAMESPACE}\n"
        (workdir / "Trial.lean").write_text(trial_text)
        proc = _run_lean(env, ["Trial.lean"], cwd=workdir)
        trial_log = proc.stdout
        (workdir / "trial.log").write_text(trial_log)
        header_lines = header.count("\n")
        failed = set()
        for match in re.finditer(r"Trial\.lean:(\d+):\d+: error", trial_log):
            idx = int(match.group(1)) - header_lines - 1
            if not 0 <= idx < len(generated):
                raise RuntimeError(
                    "Lean error outside generated check lines (broken "
                    f"imports/preamble?): {trial_log[:1000]}")
            failed.add(idx)
        if proc.returncode != 0 and not failed:
            raise RuntimeError(f"Trial.lean failed without attributable "
                               f"errors: {trial_log[:1000]}")
        for idx, attempt in enumerate(generated):
            attempt["status"] = "failed" if idx in failed else "survived-trial"

    survivors = [a for a in generated if a["status"] == "survived-trial"]
    checked_log = ""
    axiom_map = {}
    if survivors:
        checked_text = header + "".join(a["line_text"] + "\n" for a in survivors) \
            + "".join(f"#print axioms {a['theorem']}\n" for a in survivors) \
            + f"end {NAMESPACE}\n"
        (workdir / "Checked.lean").write_text(checked_text)
        proc = _run_lean(env, ["Checked.lean"], cwd=workdir)
        checked_log = proc.stdout
        (workdir / "checked.log").write_text(checked_log)
        if proc.returncode != 0:
            raise RuntimeError("clean recompile of survivors failed; no "
                               f"positive evidence recorded: {checked_log[:1000]}")
        axiom_map = _parse_axioms(checked_log, [a["theorem"] for a in survivors])
        for attempt in survivors:
            attempt["axioms"] = axiom_map[attempt["theorem"]]
            if "sorryAx" in attempt["axioms"]:
                attempt["status"] = "rejected-sorryAx"
                attempt["detail"] = ("axiom audit contains sorryAx; admitted "
                                     "proof is not evidence")
            else:
                attempt["status"] = "proved"

    rows = []
    for pair_idx, pair in enumerate(pairs):
        pair_attempts = [a for a in attempts if a["pair_idx"] == pair_idx]
        winner = next((a for a in pair_attempts if a["status"] == "proved"), None)
        attempt_rows = [{
            "kind": a["spec"].kind,
            "theorem": f"{NAMESPACE}.{a['theorem']}",
            "status": a["status"],
            "detail": a["detail"],
            "statement": a["spec"].statement,
            "proof_term": a["spec"].proof_term,
            "hypotheses": list(a["spec"].hypotheses),
            "axioms": a.get("axioms"),
        } for a in pair_attempts]
        if winner is None:
            cls, proof, owner, axioms, hypotheses = \
                "unresolved", None, None, [], []
            note = ("no check replayed successfully; unresolved is not "
                    "inequivalence -- only a verified separating instance "
                    "licenses a negative edge")
        else:
            spec = winner["spec"]
            if spec.kind == "rfl":
                cls = "exact-structural" if pair.same_body else \
                    "kernel-definitional"
            else:
                cls = _KIND_TO_CLASS[spec.kind]
            proof = winner["line_text"]
            if spec.owner:
                owner = spec.owner
            elif spec.proof_term and _NAME_RE.fullmatch(spec.proof_term.strip()):
                owner = spec.proof_term.strip()
            else:
                owner = f"{NAMESPACE}.{winner['theorem']}"
            axioms = winner["axioms"]
            hypotheses = list(spec.hypotheses)
            note = {
                "exact-structural": "same body tree and rfl replayed",
                "kernel-definitional": "rfl replayed despite different/unknown "
                                       "body trees",
                "proved-logical-iff": "iff proof replayed; hypotheses/direction "
                                      "as stated",
                "proved-propositional": "propositional proof replayed as stated",
                "conditional": "proved only under the recorded hypotheses; "
                               "not discharged",
                "verified-separating-counterexample":
                    "separating instance replayed; negative edge licensed",
            }[cls]
        rows.append({
            "left": pair.left,
            "right": pair.right,
            "class": cls,
            "proof": proof,
            "owner": owner,
            "axioms": axioms,
            "toolchain": toolchain,
            "env_digest": env_digest,
            # checked_edge index aliases + attempt-level detail
            "relation": cls,
            "theorem_name": (f"{NAMESPACE}.{winner['theorem']}"
                             if winner else ""),
            "environment": env_digest,
            "hypotheses": hypotheses,
            "same_body": pair.same_body,
            "universe_count": pair.universe_counts()[0]
                if pair.universe_counts()[0] == pair.universe_counts()[1]
                else list(pair.universe_counts()),
            "imports": list(env.imports),
            "lean_path": env.effective_lean_path(),
            "attempts": attempt_rows,
            "note": note,
        })

    result = VerifyResult(rows=rows, toolchain=toolchain,
                          env_digest=env_digest, trial_log=trial_log,
                          checked_log=checked_log, workdir=str(workdir))
    if out_path is not None:
        Path(out_path).write_text(result.to_json())
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Replay Lean checks for candidate pairs; emit "
                    "checked_edge JSON rows. AuthorityEffect: None.")
    parser.add_argument("candidates", help="JSON list of candidate pair dicts")
    parser.add_argument("--lean", default=None, help="path to lean binary")
    parser.add_argument("--import", dest="imports", action="append", default=[],
                        help="module to import (repeatable)")
    parser.add_argument("--lean-path", action="append", default=[],
                        help="extra LEAN_PATH entry (repeatable)")
    parser.add_argument("--workdir", default=".",
                        help="scratch dir for Trial.lean/Checked.lean/logs")
    parser.add_argument("--out", default=None, help="write JSON rows here")
    args = parser.parse_args(argv)
    pairs = json.loads(Path(args.candidates).read_text())
    env = LeanEnv(lean_bin=args.lean, imports=tuple(args.imports),
                  lean_path=tuple(args.lean_path), workdir=args.workdir)
    result = verify_pairs(pairs, env=env, out_path=args.out)
    print(json.dumps({"counts": result.counts, "toolchain": result.toolchain,
                      "env_digest": result.env_digest,
                      "unresolved": result.counts["unresolved"]}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())

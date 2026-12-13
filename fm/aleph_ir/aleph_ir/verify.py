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
``kernel-checked-statement``, and ``unresolved``.

Kernel-checked statement vs validated edge contract (MUSE-IR-002 slice B):
a replayed proof only shows the supplied statement, as written, is true.
It promotes the pair to a relation-specific class only when the statement
*structurally* matches the claimed edge contract (see
``classify_statement_contract``): equivalence is an ``Eq``/``Iff`` between
applications of the two declarations to identical arguments (under a
``∀`` telescope where applicable), separation is a separating instance
``L args ∧ ¬ R args`` (concrete, or under ``∃``/``∀`` binders), and a
conditional is an implication whose antecedents are exactly the recorded
hypotheses and whose conclusion relates the two declarations.  Caller
``kind`` plus mere name-mention never promotes: a proved statement whose
shape does not match its claimed contract is recorded as
``kernel-checked-statement`` with ``edge_promoted=False`` -- the statement
evidence is retained, the edge stays unresolved.  A failed ``rfl`` is
*unresolved*, never inequivalence:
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
(plus attempt-level detail and aliases for the index relation).  Rows also
carry the shared evidence-schema fields (``aleph_ir.schemas``,
MUSE-IR-002 slice D): ``schema_version``, coarse ``evidence``
(RFL/IFF/SEPARATED/UNRESOLVED, mapped from ``class``), and
``toolchain_version`` (bare version normalized from the full recorded
``toolchain`` string, which is preserved verbatim), so consumers such as
``evaluate.load_edges`` ingest verifier output with no manual conversion.

Environment fingerprint: ``env_digest`` (alias
``env_partial_fingerprint``) is a *partial* replay fingerprint, not a
provenance binding, and must not be used as one
(``env_provenance_binding_use="prohibited"`` on every row).  The manifest
behind it (``VerifyResult.env_manifest``; the ``compute_env_digest``
payload) hashes the compiler executable contents, the preamble, and the
resolved ``.olean`` artifacts of the direct imports plus their transitive
closure as discovered from module sources, and records the working
directory, the effective ``LEAN_PATH`` value, and the search roots used.
Known gaps (shared libraries, unrecorded environment variables,
elaboration-time IO, the implicit ``Init`` prelude closure, transitive
imports of ``.olean``-only modules) are listed in the manifest's
``completeness.gaps``; see ``compute_env_digest``.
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

try:  # shared evidence schema (normal package import)
    from . import schemas as _schemas
except ImportError:  # pragma: no cover - loose-script use
    _schemas = None  # type: ignore

CLASSES = (
    "exact-structural",
    "kernel-definitional",
    "proved-propositional",
    "proved-logical-iff",
    "conditional",
    "verified-separating-counterexample",
    "kernel-checked-statement",
    "unresolved",
)

# The environment digest is a partial replay fingerprint.  It is labelled
# as such in every output row and must never be used to bind provenance:
# completeness cannot be guaranteed (see compute_env_digest gaps).
ENV_FINGERPRINT_KIND = "partial-replay-fingerprint"
ENV_PROVENANCE_BINDING_USE = "prohibited"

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


# ---------------------------------------------------------------------------
# Structural statement-shape checker (MUSE-IR-002 slice B).
#
# A conservative recursive-descent parser for the single-line Lean Prop
# fragments accepted as check statements.  It exists to answer one
# question: does the elaborated proposition, as written, have the shape
# of the claimed edge contract between the two declarations?  Anything
# the parser cannot handle (tactics, let/fun/match, exotic notation,
# short names relying on `open`, differing argument terms, ...) is *not*
# a validated contract: the statement may still kernel-check, but the
# edge is never promoted on it.  Name-mention/substring tests are not
# used anywhere in classification.
#
# AST nodes are tuples: ("name", dotted_name, universes|None),
# ("app", (head, arg, ...)), ("forall"/"exists", binders, body),
# ("and"/"or"/"iff"/"arrow"/"eq"/"ne", lhs, rhs), ("not", x),
# ("cmp"/"infix", op, lhs, rhs), ("ascribe", x, type), ("tuple", items),
# ("list", items), ("num"/"str", text), ("unit",), ("neg", x).
# Parentheses are transparent.  Argument equality is AST equality.

class _ShapeParseError(ValueError):
    pass


@dataclass(frozen=True)
class ContractVerdict:
    """Whether a statement shape validates the claimed edge contract."""
    validated: bool
    shape: str | None        # e.g. "iff", "separating-instance", None
    detail: str


_IDENT_START = r"A-Za-z_\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u024f\u0370-\u03ff\u1f00-\u1fff"
_IDENT_CONT = _IDENT_START + r"0-9'"
_TOKEN_RE = re.compile(
    r"\s*(?:"
    r"(?P<quoted>«[^»]+»)"
    rf"|(?P<name>[{_IDENT_START}][{_IDENT_CONT}]*[!?]?)"
    r"|(?P<num>0[xX][0-9a-fA-F_]+|[0-9][0-9_]*)"
    r'|(?P<str>"(?:[^"\\]|\\.)*")'
    r"|(?P<sym><->|->|↔|→|∧|∨|¬|∀|∃|≠|≤|≥|⟨|⟩|\+\+|::|∘|·)"
    r"|(?P<punct>[()\[\]{},:=<>+\-*/%^@.])"
    r")")
_OPAQUE_KEYWORDS = frozenset({
    "fun", "let", "match", "if", "then", "else", "do", "by", "have",
    "show", "return", "where", "instance", "structure", "class",
})
_INFIX = {  # token -> (node kind, precedence, right-associative)
    "↔": ("iff", 20, False), "<->": ("iff", 20, False),
    "→": ("arrow", 25, True), "->": ("arrow", 25, True),
    "∨": ("or", 30, True),
    "∧": ("and", 35, True),
    "=": ("eq", 50, False), "≠": ("ne", 50, False),
    "<": ("cmp", 50, False), ">": ("cmp", 50, False),
    "≤": ("cmp", 50, False), "≥": ("cmp", 50, False),
    "++": ("infix", 65, True), "::": ("infix", 65, True),
    "+": ("infix", 65, False), "-": ("infix", 65, False),
    "*": ("infix", 70, False), "/": ("infix", 70, False),
    "%": ("infix", 70, False), "^": ("infix", 80, True),
    "∘": ("infix", 80, True),
}


def _tokenize_statement(text):
    tokens, pos = [], 0
    while pos < len(text):
        if text[pos:].strip() == "":
            break
        match = _TOKEN_RE.match(text, pos)
        if not match or match.end() == pos:
            raise _ShapeParseError(f"unrecognised token at {text[pos:pos + 12]!r}")
        kind = match.lastgroup
        tokens.append((kind, match.group(kind)))
        pos = match.end()
    tokens.append(("eof", ""))
    return tokens


class _StatementParser:
    def __init__(self, text):
        self.tokens = _tokenize_statement(text)
        self.pos = 0

    def peek(self, ahead=0):
        idx = min(self.pos + ahead, len(self.tokens) - 1)
        return self.tokens[idx]

    def next(self):
        token = self.tokens[self.pos]
        self.pos += 1
        return token

    def expect(self, value):
        kind, got = self.next()
        if got != value:
            raise _ShapeParseError(f"expected {value!r}, got {got!r}")

    def parse(self):
        node = self.parse_expr(0)
        if self.peek()[0] != "eof":
            raise _ShapeParseError(f"trailing tokens at {self.peek()[1]!r}")
        return node

    def parse_expr(self, min_prec):
        kind, value = self.peek()
        if value in ("¬",):
            self.next()
            left = ("not", self.parse_expr(40))
        elif value in ("∀", "∃") or value in ("forall", "exists"):
            left = self._parse_binder()
        elif value == "-":
            self.next()
            left = ("neg", self.parse_atom())
        else:
            left = self._parse_app()
        while True:
            kind, value = self.peek()
            op = _INFIX.get(value)
            if op is None or op[1] < min_prec:
                return left
            self.next()
            node_kind, prec, right_assoc = op
            rhs = self.parse_expr(prec if right_assoc else prec + 1)
            if node_kind in ("cmp", "infix"):
                left = (node_kind, value, left, rhs)
            else:
                left = (node_kind, left, rhs)

    def _parse_binder(self):
        _, value = self.next()
        binder_kind = "forall" if value in ("∀", "forall") else "exists"
        groups = []
        while True:
            kind, value = self.peek()
            if value in ("(", "{", "["):
                closer = {"(": ")", "{": "}", "[": "]"}[value]
                self.next()
                if value == "[":
                    # Instance binder: shape of the body is what matters.
                    self.parse_expr(0)
                    groups.append(((), None))
                else:
                    names = []
                    while self.peek()[0] == "name":
                        names.append(self.next()[1])
                        if self.peek()[1] == ":":
                            break
                    self.expect(":")
                    groups.append((tuple(names), self.parse_expr(0)))
                self.expect(closer)
            elif kind == "name":
                names = []
                while self.peek()[0] == "name":
                    names.append(self.next()[1])
                    if self.peek()[1] in (":", ","):
                        break
                if self.peek()[1] == ":":
                    self.next()
                    groups.append((tuple(names), self.parse_expr(0)))
                else:
                    groups.append((tuple(names), None))
            else:
                raise _ShapeParseError(f"bad binder at {value!r}")
            if self.peek()[1] == ",":
                self.next()
                break
            if self.peek()[0] == "eof":
                raise _ShapeParseError("binder without body")
        return (binder_kind, tuple(groups), self.parse_expr(0))

    def _starts_atom(self):
        kind, value = self.peek()
        if kind in ("num", "str", "quoted"):
            return True
        if kind == "name":
            return value not in _OPAQUE_KEYWORDS and \
                value not in ("forall", "exists")
        return value in ("(", "⟨", "[", "@")

    def _parse_app(self):
        head = self.parse_atom()
        args = []
        while self._starts_atom():
            args.append(self.parse_atom())
        if args:
            return ("app", (head, *args))
        return head

    def parse_atom(self):
        kind, value = self.next()
        if value == "(":
            if self.peek()[1] == ")":
                self.next()
                return ("unit",)
            node = self.parse_expr(0)
            if self.peek()[1] == ":":
                self.next()
                node = ("ascribe", node, self.parse_expr(0))
            self.expect(")")
            return node
        if value == "⟨":
            items = [self.parse_expr(0)]
            while self.peek()[1] == ",":
                self.next()
                items.append(self.parse_expr(0))
            self.expect("⟩")
            return ("tuple", tuple(items))
        if value == "[":
            items = []
            if self.peek()[1] != "]":
                items.append(self.parse_expr(0))
                while self.peek()[1] == ",":
                    self.next()
                    items.append(self.parse_expr(0))
            self.expect("]")
            return ("list", tuple(items))
        if kind == "num":
            return ("num", value.replace("_", ""))
        if kind == "str":
            return ("str", value)
        if value == "@" or kind in ("name", "quoted"):
            if value == "@":
                kind, value = self.next()
                if kind not in ("name", "quoted"):
                    raise _ShapeParseError("expected name after @")
            if value in _OPAQUE_KEYWORDS:
                raise _ShapeParseError(f"opaque construct {value!r}")
            parts = [value]
            universes = None
            while self.peek()[1] == ".":
                next_kind, next_value = self.peek(1)
                if next_value == "{":
                    self.next()  # .
                    self.next()  # {
                    depth, collected = 1, []
                    while depth:
                        tok_kind, tok_value = self.next()
                        if tok_kind == "eof":
                            raise _ShapeParseError("unclosed universe list")
                        if tok_value == "{":
                            depth += 1
                        elif tok_value == "}":
                            depth -= 1
                            if depth == 0:
                                break
                        collected.append(tok_value)
                    universes = tuple(collected)
                    break
                if next_kind in ("name", "quoted", "num"):
                    self.next()  # .
                    parts.append(self.next()[1])
                else:
                    break
            name = ".".join(parts)
            if name.startswith("_root_."):
                name = name[len("_root_."):]
            return ("name", name, universes)
        raise _ShapeParseError(f"unexpected token {value!r}")


def _parse_statement(text):
    if not isinstance(text, str) or not text.strip():
        raise _ShapeParseError("empty statement")
    return _StatementParser(text.strip()).parse()


def _strip_binder(node, binder_kind):
    binders = []
    while node[0] == binder_kind:
        binders.extend(node[1])
        node = node[2]
    return binders, node


def _decl_app(node):
    """(head_name, args) if node is a declaration applied to arguments."""
    if node[0] == "name":
        return node[1], ()
    if node[0] == "app" and node[1][0][0] == "name":
        return node[1][0][1], node[1][1:]
    return None


def _pair_apps(lhs, rhs, left, right):
    """Both sides apply the two declarations to identical arguments."""
    a, b = _decl_app(lhs), _decl_app(rhs)
    if a is None or b is None:
        return False
    if {a[0], b[0]} != {left, right}:
        return False
    if left != right and a[0] == b[0]:
        return False
    return a[1] == b[1]


def _is_eq_shape(node, left, right):
    _, body = _strip_binder(node, "forall")
    return body[0] == "eq" and _pair_apps(body[1], body[2], left, right)


def _is_iff_shape(node, left, right):
    _, body = _strip_binder(node, "forall")
    return body[0] == "iff" and _pair_apps(body[1], body[2], left, right)


def _is_separating_body(body, left, right):
    if body[0] != "and":
        return False
    for positive, negative in ((body[1], body[2]), (body[2], body[1])):
        if negative[0] != "not":
            continue
        a, b = _decl_app(positive), _decl_app(negative[1])
        if a is None or b is None:
            continue
        if {a[0], b[0]} == {left, right} and a[0] != b[0] and a[1] == b[1]:
            return True
    return False


def _is_separating_shape(node, left, right):
    _, body = _strip_binder(node, "forall")
    _, body = _strip_binder(body, "exists")
    _, body = _strip_binder(body, "forall")
    return _is_separating_body(body, left, right)


def _is_and_pair_shape(node, left, right):
    _, body = _strip_binder(node, "forall")
    return body[0] == "and" and _pair_apps(body[1], body[2], left, right)


def _describe_shape(node):
    _, body = _strip_binder(node, "forall")
    _, body = _strip_binder(body, "exists")
    if body[0] in ("eq", "iff", "and", "or", "arrow", "ne"):
        def side(n):
            app = _decl_app(n)
            if app is not None:
                return app[0]
            if n[0] == "not":
                inner = _decl_app(n[1])
                return "¬" + (inner[0] if inner else n[1][0])
            return n[0]
        return f"{body[0]}({side(body[1])}, {side(body[2])})"
    return body[0]


def classify_statement_contract(kind, statement, left, right, hypotheses=()):
    """Validate a check statement against its claimed edge contract.

    Conservative and structural (never substring/name-mention):

    * ``rfl`` -- generated ``@left = @right := rfl``; valid by construction.
    * ``iff`` -- ``[∀ telescope,] L args ↔ R args`` (either order,
      identical argument ASTs) -> ``proved-logical-iff``.
    * ``propositional`` -- ``[∀ telescope,] L args = R args`` ->
      ``proved-propositional``.
    * ``separating`` -- ``[∀/∃ binders,] L args ∧ ¬ R args`` (either
      order, identical arguments; the pilot adjudication form) ->
      ``verified-separating-counterexample``.
    * ``conditional`` -- ``[∀ telescope,] H₁ → … → conclusion`` where the
      antecedents (a conjunction antecedent is flattened) are exactly the
      recorded ``hypotheses`` as ASTs, and the conclusion is an Eq/Iff/
      separating/And-of-both shape relating the pair -> ``conditional``.

    Kind and shape must agree: an Eq labelled ``iff`` (or vice versa)
    does not promote.  Unparseable or non-matching statements return
    ``validated=False``; if such a statement kernel-checks it is
    evidence about that statement only (``kernel-checked-statement``),
    never about the edge.
    """
    if kind == "rfl":
        return ContractVerdict(True, "eq-rfl-generated",
                               "generated @left = @right := rfl check")
    if kind not in _KIND_TO_CLASS:
        return ContractVerdict(False, None, f"unknown check kind {kind!r}")
    try:
        node = _parse_statement(statement)
    except _ShapeParseError as exc:
        return ContractVerdict(False, None,
                               f"statement shape not recognised: {exc}")
    if kind == "iff" and _is_iff_shape(node, left, right):
        return ContractVerdict(True, "iff",
                               "Iff between the two declarations applied "
                               "to identical arguments")
    if kind == "propositional" and _is_eq_shape(node, left, right):
        return ContractVerdict(True, "eq",
                               "Eq between the two declarations applied "
                               "to identical arguments")
    if kind == "separating" and _is_separating_shape(node, left, right):
        return ContractVerdict(True, "separating-instance",
                               "one declaration holds and the other fails "
                               "on identical arguments")
    if kind == "conditional":
        verdict = _conditional_verdict(node, left, right, hypotheses)
        if verdict is not None:
            return verdict
    return ContractVerdict(
        False, None,
        f"statement shape {_describe_shape(node)} does not match the "
        f"claimed {kind!r} edge contract for {left} / {right}")


def _conditional_verdict(node, left, right, hypotheses):
    _, body = _strip_binder(node, "forall")
    antecedents = []
    while body[0] == "arrow":
        antecedent = body[1]
        # Flatten a conjunction antecedent into its conjuncts.
        stack = [antecedent]
        flat = []
        while stack:
            item = stack.pop()
            if item[0] == "and":
                stack.extend((item[2], item[1]))
            else:
                flat.append(item)
        antecedents.extend(flat)
        body = body[2]
    if not antecedents:
        return None
    try:
        recorded = [_parse_statement(h) for h in hypotheses]
    except _ShapeParseError:
        return None
    if recorded != antecedents:
        return ContractVerdict(
            False, None,
            "conditional antecedents do not match the recorded "
            "hypotheses structurally")
    if (_is_eq_shape(body, left, right) or _is_iff_shape(body, left, right)
            or _is_separating_shape(body, left, right)
            or _is_and_pair_shape(body, left, right)):
        return ContractVerdict(
            True, "conditional-implication",
            "implication from exactly the recorded hypotheses to a "
            "conclusion relating the two declarations")
    return None


@dataclass
class CheckSpec:
    """One attempted check for a pair.

    ``kind='rfl'`` needs nothing else.  Other kinds need an explicit
    single-line ``statement`` (a Lean Prop whose shape must match the
    claimed edge contract, see ``classify_statement_contract``) and a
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
    hashed into the partial environment fingerprint (``env_digest``; see
    ``compute_env_digest``) and scanned for admissions."""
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
    env_manifest: dict = field(default_factory=dict)

    @property
    def env_partial_fingerprint(self):
        """``env_digest`` under its honest name: a partial replay
        fingerprint, prohibited as a provenance binding."""
        return self.env_digest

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


def _sha256_file(path):
    digest = hashlib.sha256()
    size = 0
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
            size += len(chunk)
    return digest.hexdigest(), size


def _file_record(path):
    """{path, sha256, size} for a file, or a recorded miss (never guessed)."""
    if path is None:
        return None
    path = Path(path)
    try:
        sha, size = _sha256_file(path)
    except OSError as exc:
        return {"path": str(path), "sha256": None, "size": None,
                "error": f"{type(exc).__name__}: {exc}"}
    return {"path": str(path), "sha256": sha, "size": size}


def _module_components(module):
    """Split a module name on dots outside «quoted» components.

    ``Aleph.«0.2.1.3.0.FiniteReportWidth»`` is two components; the file is
    ``Aleph/0.2.1.3.0.FiniteReportWidth.olean``.
    """
    parts, current, quoted = [], "", False
    for char in module:
        if char == "«":
            quoted = True
            continue
        if char == "»":
            quoted = False
            continue
        if char == "." and not quoted:
            parts.append(current)
            current = ""
            continue
        current += char
    parts.append(current)
    return parts


def _module_relpath(module, suffix):
    return Path("/".join(_module_components(module)) + suffix)


def _parse_source_imports(source_path):
    """Import declarations from a module source header, or None.

    Reads only the header region (copyright block comments, ``module`` /
    ``prelude`` lines, then ``[public|private] import`` lines) and stops
    at the first other line.  Used solely to discover the transitive
    module closure; the source is hashed into the manifest but its
    correspondence with the resolved ``.olean`` is not verified (a stale
    source could misstate the closure -- recorded as a gap).
    """
    try:
        text = Path(source_path).read_text(errors="replace")
    except OSError:
        return None
    imports, in_comment = [], False
    for line in text.splitlines():
        stripped = line.strip()
        if in_comment:
            if "-/" in stripped:
                in_comment = False
            continue
        if stripped.startswith("/-"):
            if "-/" not in stripped[2:]:
                in_comment = True
            continue
        if not stripped or stripped.startswith("--"):
            continue
        if stripped in ("module", "prelude"):
            continue
        match = re.fullmatch(
            r"(?:public\s+|private\s+)?import\s+(.+)", stripped)
        if match:
            for name in match.group(1).split():
                if _NAME_RE.fullmatch(name):
                    imports.append(name)
            continue
        break
    return imports


def _resolve_under(roots, relpath):
    """First existing file for relpath under roots, with its root."""
    for root in roots:
        candidate = Path(root) / relpath
        if candidate.is_file():
            return candidate, Path(root)
    return None, None


def compute_env_digest(env, toolchain):
    """Partial replay fingerprint + manifest for the checking environment.

    Returns ``(digest, manifest)``.  The digest is a *partial*
    fingerprint (``ENV_FINGERPRINT_KIND``) and is **prohibited** as a
    provenance binding (``ENV_PROVENANCE_BINDING_USE``): completeness
    cannot be guaranteed, and the manifest says exactly where it stops.

    What is bound into the digest:

    * toolchain string and the compiler executable's resolved path,
      real path, size, and SHA-256 of its contents;
    * the preamble hash and check namespace;
    * the working directory (the subprocess cwd for checks; relative
      ``LEAN_PATH`` entries resolve against it -- note the cwd itself is
      *not* a Lean search root unless listed in ``LEAN_PATH``, verified
      against Lean 4.35.0), the process cwd, the effective ``LEAN_PATH``
      value, recorded ``LEAN_*``/loader environment variables, and the
      ordered search roots actually used for resolution (``LEAN_PATH``
      entries, then the compiler library directory derived from the
      executable path);
    * for every direct import, the implicit ``Init`` prelude, and their
      transitive closure as discovered from module sources: resolved
      artifact path, SHA-256 and size of the ``.olean`` and of any
      ``.ilean`` / ``.olean.private`` / ``.olean.server`` companions,
      plus the source path/hash used for closure discovery.

    Known gaps, recorded in ``manifest["completeness"]["gaps"]``:
    shared libraries the executable loads are not hashed; environment
    variables outside the recorded subset are not captured;
    elaboration-time IO (plugins, ``initialize``, file reads by macros
    in imported modules or the preamble) is not captured; the implicit
    ``Init`` prelude artifact is hashed but its own transitive closure
    is not enumerated (import ``Init`` explicitly to enumerate it, at
    the cost of hashing the whole prelude); modules whose source cannot
    be located contribute their artifact but not their transitive
    imports; a located source is not verified to be the source the
    ``.olean`` was built from; if the executable is a shim (e.g. elan)
    the derived library directory may not exist and library modules may
    be unresolved.  Unresolved modules are listed, never guessed.
    """
    lean_bin = env.resolved_lean()
    lean_real = os.path.realpath(lean_bin)
    workdir = Path(env.workdir)
    cwd = (workdir if workdir.is_absolute()
           else Path.cwd() / workdir).resolve()
    lean_path_entries = env.effective_lean_path()
    lean_path_value = os.pathsep.join(lean_path_entries)

    def resolve_entry(entry):
        path = Path(entry)
        return path.resolve() if path.is_absolute() else (cwd / path).resolve()

    search_roots = [{"origin": f"LEAN_PATH[{i}]", "entry": entry,
                     "resolved": str(resolve_entry(entry))}
                    for i, entry in enumerate(lean_path_entries)]
    libdir = Path(lean_real).parent.parent / "lib" / "lean"
    libdir_exists = libdir.is_dir()
    if libdir_exists:
        search_roots.append({"origin": "compiler-libdir", "entry": None,
                             "resolved": str(libdir)})
    artifact_roots = [Path(r["resolved"]) for r in search_roots]

    src_entries = [e for e in os.environ.get("LEAN_SRC_PATH", "").split(os.pathsep)
                   if e]
    prefix = Path(lean_real).parent.parent
    source_roots = [resolve_entry(e) for e in src_entries]
    for candidate in (prefix / "src" / "lean", prefix / "src" / "lean" / "lake"):
        if candidate.is_dir():
            source_roots.append(candidate)

    direct = list(env.imports)
    # Every generated check file also loads the Init prelude implicitly,
    # unless Init is already a direct import (then it is expanded).
    queue = [(module, True, False) for module in direct]
    if "Init" not in direct:
        queue.append(("Init", False, True))
    artifacts, seen, gaps = [], set(), []
    while queue:
        module, is_direct, is_implicit = queue.pop(0)
        if module in seen:
            continue
        seen.add(module)
        olean, olean_root = _resolve_under(
            artifact_roots, _module_relpath(module, ".olean"))
        record = {
            "module": module,
            "direct": is_direct,
            "implicit_prelude": is_implicit,
            "resolved_path": str(olean) if olean else None,
            "sha256": None,
            "size": None,
            "companions": {},
            "source_path": None,
            "source_sha256": None,
            "transitive_discovery": None,
            "imports_found": [],
        }
        if olean is None:
            record["transitive_discovery"] = "unresolved"
            gaps.append(f"module {module} not resolved under the recorded "
                        "search roots; its artifact and transitive imports "
                        "are not bound")
        else:
            file_rec = _file_record(olean)
            record["sha256"], record["size"] = file_rec["sha256"], file_rec["size"]
            for suffix in (".ilean", ".olean.private", ".olean.server"):
                companion = Path(str(olean)[:-len(".olean")] + suffix)
                if companion.is_file():
                    record["companions"][suffix] = _file_record(companion)
        if is_implicit:
            record["transitive_discovery"] = "not-expanded-implicit-prelude"
        else:
            roots = ([olean_root] if olean_root else []) + source_roots \
                + artifact_roots + [cwd]
            source, _ = _resolve_under(roots, _module_relpath(module, ".lean"))
            if source is None:
                record["transitive_discovery"] = "source-unavailable"
                gaps.append(f"module {module}: no source located, so its "
                            "transitive imports are not enumerated (the "
                            ".olean itself is hashed)")
            else:
                source_rec = _file_record(source)
                record["source_path"] = str(source)
                record["source_sha256"] = source_rec["sha256"]
                found = _parse_source_imports(source)
                if found is None:
                    record["transitive_discovery"] = "source-unreadable"
                else:
                    record["transitive_discovery"] = "source"
                    record["imports_found"] = found
                    for dep in found:
                        if dep not in seen:
                            queue.append((dep, False, False))
        artifacts.append(record)
    artifacts.sort(key=lambda r: r["module"])
    unresolved = [r["module"] for r in artifacts if r["resolved_path"] is None]

    exe_record = _file_record(lean_real)
    if exe_record["sha256"] is None:
        gaps.append("compiler executable contents could not be hashed")
    if not libdir_exists:
        gaps.append(f"compiler library directory {libdir} does not exist "
                    "(shim executable?); library modules may be unresolved")
    gaps.extend([
        "shared libraries loaded by the compiler executable are not hashed",
        "environment variables outside the recorded subset are not captured",
        "elaboration-time IO (plugins, initialize blocks, macro file reads "
        "in imported modules or the preamble) is not captured",
        "the implicit Init prelude artifact is hashed but its transitive "
        "closure is not enumerated unless Init is imported explicitly",
        "a located module source is not verified to be the source its "
        ".olean was built from; it is used only to discover transitive imports",
    ])
    recorded_env = {k: os.environ[k] for k in sorted(os.environ)
                    if k.startswith("LEAN_")
                    or k in ("LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH",
                             "DYLD_FALLBACK_LIBRARY_PATH")}
    manifest = {
        "schema": "aleph_ir.env_fingerprint/v2",
        "fingerprint_kind": ENV_FINGERPRINT_KIND,
        "provenance_binding_use": ENV_PROVENANCE_BINDING_USE,
        "completeness": {"complete": False, "gaps": gaps},
        "toolchain": toolchain,
        "lean_bin": lean_bin,
        "lean_executable": {"path": lean_bin, "realpath": lean_real,
                            "sha256": exe_record["sha256"],
                            "size": exe_record["size"]},
        "cwd": str(cwd),
        "process_cwd": str(Path.cwd()),
        "lean_path": lean_path_entries,
        "lean_path_value": lean_path_value,
        "recorded_env": recorded_env,
        "search_roots": search_roots,
        "source_roots": [str(r) for r in source_roots],
        "imports": direct,
        "import_artifacts": {
            r["module"]: r["sha256"] for r in artifacts if r["direct"]},
        "artifacts": artifacts,
        "unresolved_modules": unresolved,
        "preamble_sha256": hashlib.sha256(env.preamble.encode()).hexdigest(),
        "namespace": NAMESPACE,
    }
    canonical = json.dumps(manifest, sort_keys=True, ensure_ascii=False)
    return hashlib.sha256(canonical.encode()).hexdigest(), manifest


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
        # No name-mention validation: whether the statement is about this
        # pair in the claimed relation is decided structurally by
        # classify_statement_contract at classification time.  A proved
        # statement whose shape does not match the claimed contract is
        # kernel-checked-statement evidence, never a promoted edge --
        # it is data, not a malformed candidate.
        if spec.kind == "conditional":
            if not spec.hypotheses:
                raise ValueError("conditional check needs recorded hypotheses")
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
    attempt is data, not an exception: the pair is ``unresolved``.  A
    proved statement whose shape does not match its claimed edge
    contract (``classify_statement_contract``) is likewise data: the
    pair is ``kernel-checked-statement`` with ``edge_promoted=False``.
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
                "contract": classify_statement_contract(
                    spec.kind, spec.statement, pair.left, pair.right,
                    spec.hypotheses),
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
        # A relation-specific class requires both a replayed proof and a
        # statement shape validating the claimed edge contract.  The
        # first proved+validated attempt wins; a proved but
        # shape-mismatched attempt is retained as kernel-checked
        # statement evidence and does not block a later validated one.
        winner = next((a for a in pair_attempts
                       if a["status"] == "proved"
                       and a["contract"].validated), None)
        statement_only = None
        if winner is None:
            statement_only = next(
                (a for a in pair_attempts if a["status"] == "proved"), None)
        shown = winner if winner is not None else statement_only
        attempt_rows = [{
            "kind": a["spec"].kind,
            "theorem": f"{NAMESPACE}.{a['theorem']}",
            "status": a["status"],
            "detail": a["detail"],
            "statement": a["spec"].statement,
            "proof_term": a["spec"].proof_term,
            "hypotheses": list(a["spec"].hypotheses),
            "axioms": a.get("axioms"),
            "statement_evidence": ("kernel-checked-statement"
                                   if a["status"] == "proved" else None),
            "contract_validated": a["contract"].validated,
            "contract_shape": a["contract"].shape,
            "contract_detail": a["contract"].detail,
        } for a in pair_attempts]
        if shown is None:
            cls, proof, owner, axioms, hypotheses = \
                "unresolved", None, None, [], []
            note = ("no check replayed successfully; unresolved is not "
                    "inequivalence -- only a verified separating instance "
                    "licenses a negative edge")
        else:
            spec = shown["spec"]
            if winner is None:
                cls = "kernel-checked-statement"
            elif spec.kind == "rfl":
                cls = "exact-structural" if pair.same_body else \
                    "kernel-definitional"
            else:
                cls = _KIND_TO_CLASS[spec.kind]
            proof = shown["line_text"]
            if spec.owner:
                owner = spec.owner
            elif spec.proof_term and _NAME_RE.fullmatch(spec.proof_term.strip()):
                owner = spec.proof_term.strip()
            else:
                owner = f"{NAMESPACE}.{shown['theorem']}"
            axioms = shown["axioms"]
            hypotheses = list(spec.hypotheses)
            if cls == "kernel-checked-statement":
                note = ("statement kernel-checked as stated, but "
                        + shown["contract"].detail
                        + "; edge unresolved, not promoted")
            else:
                note = {
                    "exact-structural": "same body tree and rfl replayed",
                    "kernel-definitional": "rfl replayed despite "
                                           "different/unknown body trees",
                    "proved-logical-iff": "iff proof replayed and statement "
                                          "shape validates the iff contract",
                    "proved-propositional": "Eq proof replayed and statement "
                                            "shape validates the eq contract",
                    "conditional": "proved only under the recorded "
                                   "hypotheses; not discharged",
                    "verified-separating-counterexample":
                        "separating instance replayed and statement shape "
                        "validates the separating contract; negative edge "
                        "licensed",
                }[cls]
        rows.append({
            # shared evidence schema (aleph_ir.schemas); class/toolchain
            # below remain the verbatim fine-grained record
            "schema_version": (_schemas.EVIDENCE_SCHEMA_VERSION
                               if _schemas else 1),
            "evidence": (_schemas.CLASS_TO_EVIDENCE.get(cls, "UNRESOLVED")
                         if _schemas else "UNRESOLVED"),
            "toolchain_version": (_schemas.normalize_toolchain(toolchain)
                                  if _schemas else None),
            "left": pair.left,
            "right": pair.right,
            "class": cls,
            "proof": proof,
            "owner": owner,
            "axioms": axioms,
            "toolchain": toolchain,
            "env_digest": env_digest,
            # partial fingerprint labelling: env_digest must not be used
            # as a provenance binding (see compute_env_digest)
            "env_partial_fingerprint": env_digest,
            "env_fingerprint_kind": ENV_FINGERPRINT_KIND,
            "env_provenance_binding_use": ENV_PROVENANCE_BINDING_USE,
            "env_unresolved_modules": env_payload["unresolved_modules"],
            # kernel-checked statement vs validated edge contract
            "statement_evidence": ("kernel-checked-statement"
                                   if shown is not None else None),
            "validated_edge_contract": (winner["contract"].shape
                                        if winner is not None else None),
            "edge_promoted": winner is not None,
            # checked_edge index aliases + attempt-level detail
            "relation": cls,
            "theorem_name": (f"{NAMESPACE}.{shown['theorem']}"
                             if shown else ""),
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
                          checked_log=checked_log, workdir=str(workdir),
                          env_manifest=env_payload)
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
    parser.add_argument("--env-manifest-out", default=None,
                        help="write the partial environment fingerprint "
                             "manifest JSON here")
    args = parser.parse_args(argv)
    pairs = json.loads(Path(args.candidates).read_text())
    env = LeanEnv(lean_bin=args.lean, imports=tuple(args.imports),
                  lean_path=tuple(args.lean_path), workdir=args.workdir)
    result = verify_pairs(pairs, env=env, out_path=args.out)
    if args.env_manifest_out:
        Path(args.env_manifest_out).write_text(
            json.dumps(result.env_manifest, indent=2, ensure_ascii=False)
            + "\n")
    print(json.dumps({"counts": result.counts, "toolchain": result.toolchain,
                      "env_digest": result.env_digest,
                      "env_partial_fingerprint": result.env_digest,
                      "env_fingerprint_kind": ENV_FINGERPRINT_KIND,
                      "env_provenance_binding_use":
                          ENV_PROVENANCE_BINDING_USE,
                      "env_unresolved_modules":
                          result.env_manifest["unresolved_modules"],
                      "unresolved": result.counts["unresolved"]}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())

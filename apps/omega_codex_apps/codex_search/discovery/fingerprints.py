"""Versioned mathematical fingerprints for Lean declarations (math_fingerprint_v1).

Provides 7 distinct fingerprints for distinct discovery purposes:
1. ``exact_source_hash``: SHA-256 of exact declaration text.
2. ``declaration_identity``: SHA-256 of ``(repo, revision, module, fqn, kind)``.
3. ``alpha_normalized_type_hash``: Alpha-renaming of bound variables in type signatures.
4. ``definition_body_hash``: Normalized body hash (None when body is absent/opaque).
5. ``structural_pattern_hash``: Skeleton hash of quantifiers/connectives + structural tags.
6. ``dependency_signature``: Sorted SHA-256 over statement and proof dependency identifiers.
7. ``embedding_text_hash``: SHA-256 of canonical retrieval text (for content-addressed reuse).

Cheap structural fingerprints are discovery aids only, never equivalence certificates.
Matching fingerprints generate typed ``ComparisonObligation`` records
(``status: "candidate_unverified"``, ``authority_effect: "None"``) without merging or
erasing distinct declarations.
"""

from __future__ import annotations

import collections
import hashlib
import re
from typing import Any

FINGERPRINT_SCHEMA_VERSION = "math_fingerprint_v1"
ALPHA_VERSION = "alpha_v1"
BODY_VERSION = "body_v1"
STRUCT_VERSION = "struct_v1"
DEPS_VERSION = "deps_v1"

BINDER_GROUP_RE = re.compile(r"([(\[{])([A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'\s]*?)\s*:([^()\[\]{}]+?)([)\]}])")
FORALL_BINDER_RE = re.compile(r"(∀|fun|λ)\s+([A-Za-z_α-ωΑ-Ω][A-Za-z0-9_']*)\s*(?=(?::|=>|→|⇒|,))")
IDENT_RE = re.compile(r"\b([A-Za-z_α-ωΑ-Ω][A-Za-z0-9_']*)\b")
WS_RE = re.compile(r"\s+")

LEAN_KEYWORDS = frozenset(
    {
        "Prop",
        "Type",
        "Sort",
        "Nat",
        "Int",
        "Bool",
        "List",
        "Option",
        "Unit",
        "Empty",
        "True",
        "False",
        "Eq",
        "Ne",
        "And",
        "Or",
        "Not",
        "Exists",
        "Fin",
        "fun",
        "let",
        "in",
        "if",
        "then",
        "else",
        "match",
        "with",
        "by",
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "structure",
        "inductive",
        "class",
        "instance",
        "where",
        "forall",
        "∀",
        "∃",
    }
)


def _sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def normalize_whitespace(text: str) -> str:
    return WS_RE.sub(" ", text).strip()


DECL_PREFIX_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|unsafe|partial|meta)\s+)*"
    r"(?:theorem|lemma|def|abbrev|opaque|axiom|inductive|structure|class|instance)\s+"
    r"(?:«[^»]+»|[^\s(\[{:]+)\s*"
)


def alpha_normalize_signature(signature: str) -> str:
    """Deterministic alpha-normalization of bound variable names (alpha_v1).

    Strips any leading declaration keyword/name prefix, then replaces bound
    identifiers in explicit/implicit/instance binder groups and quantifier
    prefixes with positional placeholders ``_v0``, ``_v1``, ..., while
    preserving constant/type names and operator structure.
    """
    if not signature:
        return ""
    s = normalize_whitespace(signature)
    s = DECL_PREFIX_RE.sub("", s, count=1).strip()
    bound_names: list[str] = []
    mapping: dict[str, str] = {}

    def _register(var: str) -> str:
        if var in LEAN_KEYWORDS:
            return var
        if var not in mapping:
            mapping[var] = f"_v{len(bound_names)}"
            bound_names.append(var)
        return mapping[var]

    def _sub_group(match: re.Match[str]) -> str:
        opener, vars_raw, ty_raw, closer = match.groups()
        vars_norm = " ".join(_register(v) for v in vars_raw.split() if v)
        return f"{opener}{vars_norm} : {ty_raw.strip()}{closer}"

    s = BINDER_GROUP_RE.sub(_sub_group, s)

    def _sub_forall(match: re.Match[str]) -> str:
        kw, var = match.groups()
        return f"{kw} {_register(var)}"

    s = FORALL_BINDER_RE.sub(_sub_forall, s)

    if mapping:
        pattern = re.compile(r"\b(" + "|".join(re.escape(k) for k in sorted(mapping, key=len, reverse=True)) + r")\b")
        s = pattern.sub(lambda m: mapping[m.group(1)], s)

    return normalize_whitespace(s)


def extract_structural_tags(signature: str, body: str = "", fqn: str = "") -> list[str]:
    """Deterministic structural pattern tags for mathematical discovery."""
    combined = f"{fqn}\n{signature}\n{body}"
    low = combined.lower()
    tags: list[str] = []
    checks = [
        ("obstruction_pattern", ("obstruction", "o pi", "pi a = pi b", "≠")),
        ("factorization_pattern", ("factors", "decode", "factor", "∘")),
        ("quotient_descent", ("quotient", "obsquotient", "classconstant", "zerorel", "congruence")),
        ("refinement_chain", ("refinement", "pin", "iter", "stabiliz", "coarsest")),
        ("canonical_normal_form", ("canonical", "normalize", "structural", "normal_form", "bqnf", "llr")),
        ("cochain_exactness", ("coboundary", "cocycle", "cochain", "exact", "ker", "d0", "d1", "holonomy")),
        ("decidable_finite", ("decidable", "fin ", "fintype", "list ")),
        ("inductive_or_struct", ("inductive ", "structure ", "where")),
        ("bidirectional_equiv", ("↔", "iff")),
        ("existential_witness", ("∃", "exists ")),
    ]
    for tag, needles in checks:
        if any(needle in low for needle in needles):
            tags.append(tag)
    return tags


def structural_skeleton(signature: str) -> str:
    """Coarse connective/quantifier skeleton (struct_v1) for cross-domain discovery."""
    s = normalize_whitespace(signature)
    tokens: list[str] = []
    for tok in re.findall(r"∀|∃|→|↔|∧|∨|¬|=|≠|≤|<|∘|×|\(|\)|\[|\]|\{|\}|:", s):
        tokens.append(tok)
    return " ".join(tokens)


def build_retrieval_text(record: dict[str, Any]) -> tuple[str, bool]:
    """Build canonical declaration retrieval text without proof-body bloat.

    Contains: FQN, kind, mathematical statement (signature), explicit hypotheses,
    typeclass assumptions, docstring, owning subject, selected dependency identifiers,
    and structural tags. Preserves decisive hypotheses instead of silently truncating.
    """
    fqn = record.get("fqn") or ""
    kind = record.get("kind") or ""
    module = record.get("module") or ""
    subject = record.get("subject") or (module.split(".")[0] if module else "Aleph")
    sig = normalize_whitespace(
        record.get("elaborated_type") or record.get("signature_text") or ""
    )
    tcs = record.get("typeclass_params") or []
    stmt_deps = sorted(set(record.get("statement_deps") or record.get("module_imports") or []))[:16]
    doc = normalize_whitespace(record.get("docstring") or "")
    tags = extract_structural_tags(sig, record.get("body_text") or "", fqn)

    parts = [
        f"FQN: {fqn}",
        f"Kind: {kind}",
        f"Subject: {subject} ({module})",
        f"Statement: {sig}",
    ]
    if tcs:
        parts.append(f"Typeclasses: {'; '.join(tcs)}")
    if doc:
        parts.append(f"Docstring: {doc}")
    if stmt_deps:
        parts.append(f"Dependencies: {', '.join(stmt_deps)}")
    if tags:
        parts.append(f"StructuralTags: {', '.join(tags)}")
    return "\n".join(parts), False


def compute_fingerprints(
    record: dict[str, Any],
    *,
    repo: str = "omega_codex",
    revision: str = "",
) -> dict[str, Any]:
    """Compute all 7 versioned mathematical fingerprints for a declaration record."""
    fqn = record.get("fqn") or ""
    kind = record.get("kind") or ""
    module = record.get("module") or ""
    source_text = record.get("source_text") or record.get("elaborated_type") or fqn
    sig_raw = record.get("elaborated_type") or record.get("signature_text") or ""
    body_raw = record.get("body_text") or ""

    alpha_norm = alpha_normalize_signature(sig_raw)
    skeleton = structural_skeleton(alpha_norm)
    tags = extract_structural_tags(sig_raw, body_raw, fqn)
    deps_list = sorted(
        set(record.get("statement_deps") or []) | set(record.get("proof_deps") or [])
    )
    retrieval_text, truncated = build_retrieval_text(record)

    return {
        "schema": FINGERPRINT_SCHEMA_VERSION,
        "versions": {
            "alpha": ALPHA_VERSION,
            "body": BODY_VERSION,
            "structural": STRUCT_VERSION,
            "deps": DEPS_VERSION,
        },
        "exact_source_hash": _sha256(source_text),
        "declaration_identity": _sha256(f"{repo}|{revision}|{module}|{fqn}|{kind}"),
        "alpha_normalized_type_hash": _sha256(f"{ALPHA_VERSION}|{alpha_norm}") if alpha_norm else None,
        "definition_body_hash": _sha256(f"{BODY_VERSION}|{normalize_whitespace(body_raw)}")
        if body_raw and kind in {"def", "abbrev"}
        else None,
        "structural_pattern_hash": _sha256(f"{STRUCT_VERSION}|{skeleton}|{'/'.join(tags)}"),
        "dependency_signature": _sha256(f"{DEPS_VERSION}|{'|'.join(deps_list)}"),
        "embedding_text_hash": _sha256(retrieval_text),
        "retrieval_text": retrieval_text,
        "retrieval_text_truncated": truncated,
        "structural_tags": tags,
        "alpha_normalized_type": alpha_norm,
    }


def find_comparison_obligations(
    fingerprinted_records: list[dict[str, Any]],
    *,
    max_obligations: int = 200,
) -> list[dict[str, Any]]:
    """Generate candidate comparison obligations where distinct declarations share hashes.

    Never merges declarations or treats structural similarity as equivalence.
    """
    by_alpha: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    by_struct: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)

    for rec in fingerprinted_records:
        fp = rec.get("fingerprints") or {}
        ah = fp.get("alpha_normalized_type_hash")
        sh = fp.get("structural_pattern_hash")
        if ah:
            by_alpha[ah].append(rec)
        if sh and (fp.get("structural_tags") or []):
            by_struct[sh].append(rec)

    obligations: list[dict[str, Any]] = []
    seen_pairs: set[tuple[str, str]] = set()

    def _emit_group(group: list[dict[str, Any]], basis: str, digest: str) -> None:
        if len(group) < 2:
            return
        anchor = group[0]
        for other in group[1:6]:
            a_id = anchor.get("fqn") or ""
            b_id = other.get("fqn") or ""
            if a_id == b_id:
                continue
            pair = tuple(sorted((a_id, b_id)))
            if pair in seen_pairs:
                continue
            seen_pairs.add(pair)
            obligations.append(
                {
                    "obligation_id": f"CMP-{_sha256(basis + '|' + pair[0] + '|' + pair[1])[:12]}",
                    "basis": basis,
                    "shared_hash": digest,
                    "left_fqn": pair[0],
                    "right_fqn": pair[1],
                    "status": "candidate_unverified",
                    "authority_effect": "None",
                    "required_check": "Checked Lean equivalence/transport proof preserving declared Terms.",
                }
            )

    for h, grp in by_alpha.items():
        _emit_group(grp, "alpha_normalized_type_hash", h)
        if len(obligations) >= max_obligations:
            break
    if len(obligations) < max_obligations:
        for h, grp in by_struct.items():
            _emit_group(grp, "structural_pattern_hash", h)
            if len(obligations) >= max_obligations:
                break

    return obligations[:max_obligations]


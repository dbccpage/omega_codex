"""Collections: which part of fm/lean a file belongs to, who owns it, and where it came from.

A collection rule matches a path prefix (relative to the inventory root, ``fm/lean``).
The longest matching prefix wins. Each rule states only what has evidence; anything
else is ``UNKNOWN``. ``kind`` separates our own programmes (``internal``) from
imported material (``external``) and from collections whose files are mixed or whose
origin was not recorded (``undetermined``).

``External/<repo>`` directories are matched by a pattern rule (one collection per repo).
"""
from __future__ import annotations

from dataclasses import dataclass, field

from .values import UNKNOWN

INTERNAL = "internal"
EXTERNAL = "external"
UNDETERMINED = "undetermined"
KINDS = (INTERNAL, EXTERNAL, UNDETERMINED)


@dataclass(frozen=True)
class CollectionRule:
    prefix: str
    name: str
    kind: str
    programme: str | None
    provenance: str
    upstream_url: str | None
    upstream_revision: str | None
    license: str | None
    evidence: tuple[str, ...] = ()
    module_root: str | None = None
    per_repo: bool = False

    def to_json(self) -> dict:
        return {
            "prefix": self.prefix,
            "name": self.name,
            "kind": self.kind,
            "programme": self.programme,
            "provenance": self.provenance,
            "upstream_url": self.upstream_url,
            "upstream_revision": self.upstream_revision,
            "license": self.license,
            "module_root": self.module_root,
            "evidence": list(self.evidence),
        }


def _internal(prefix: str, programme: str, evidence: str) -> CollectionRule:
    return CollectionRule(prefix, prefix, INTERNAL, programme, "omega_codex", None, None, None, (evidence,))


DEFAULT_RULES: tuple[CollectionRule, ...] = (
    _internal("Aleph", "Aleph", "fm/lean/Aleph/_aleph_tree.json; atlas/ANA-000-ALEPH/paper.md"),
    _internal("AlephIR", "AlephIR", "omega_engine/alephir (Lean side of AlephIR)"),
    _internal("Derivations", "DAG derivations", "dag/derivations links into fm/lean/Derivations"),
    _internal("NormalForms", "Normal Forms", "atlas ANA-010 normal forms"),
    _internal("OmegaEngine", "Omega Engine", "omega_engine"),
    _internal("ProofChecks", "FM proof checks", "fm/lean/ProofChecks"),
    _internal("Verifications", "FM verifications", "fm/lean/Verifications"),
    CollectionRule(
        "Math/Gln",
        "Math/Gln",
        EXTERNAL,
        None,
        "constantterm/gln (author listed upstream as anonymous)",
        "https://github.com/constantterm/gln",
        UNKNOWN,
        "Apache-2.0",
        (
            "fm/lean/_licenses/constantterm/README.md",
            "per-file upstream_commit in fm/lean/Math/history/Gln/*.json",
        ),
        module_root="Math",
    ),
    CollectionRule(
        "Math",
        "Math (Genesis math source collection)",
        UNDETERMINED,
        UNKNOWN,
        "Genesis math collection plus 135 Omega Codex files; upstream revisions not recorded at intake",
        UNKNOWN,
        UNKNOWN,
        UNKNOWN,
        (
            "fm/lean/Math/README.md",
            "fm/lean/_licenses/source_notices.tsv (per-file credits)",
            "fm/lean/Math/history/*.json (source omega_codex = seeded 2026-12-30, origin not recorded)",
        ),
        module_root="Math",
    ),
    CollectionRule(
        "External",
        "External/<repo>",
        EXTERNAL,
        None,
        "copied upstream repository; directory suffix names a branch, not a revision",
        UNKNOWN,
        UNKNOWN,
        UNKNOWN,
        ("fm/lean/External/<repo>/LICENSE when present",),
        per_repo=True,
    ),
)

FALLBACK_RULE = CollectionRule(
    "", "<unassigned>", UNDETERMINED, UNKNOWN, UNKNOWN, UNKNOWN, UNKNOWN, UNKNOWN, ("no rule matched",)
)


@dataclass
class Catalog:
    """Longest-prefix collection lookup. Per-repo rules spawn one collection per child dir."""

    rules: tuple[CollectionRule, ...] = DEFAULT_RULES
    licenses: dict[str, str | None] = field(default_factory=dict)

    def rule_for(self, relpath: str) -> CollectionRule:
        best = FALLBACK_RULE
        for rule in self.rules:
            matches = relpath == rule.prefix or relpath.startswith(rule.prefix + "/")
            if matches and len(rule.prefix) > len(best.prefix):
                best = rule
        return best

    def collection_of(self, relpath: str) -> tuple[str, CollectionRule]:
        rule = self.rule_for(relpath)
        if rule.per_repo:
            rest = relpath[len(rule.prefix) + 1:]
            repo = rest.split("/", 1)[0] if "/" in rest else "_root"
            return f"{rule.prefix}/{repo}", rule
        return rule.prefix or rule.name, rule

    def describe(self, name: str, rule: CollectionRule) -> dict:
        """Collection description for the index; per-repo rules get their repo's license file."""
        data = rule.to_json()
        data["collection"] = name
        if rule.per_repo:
            data["name"] = name
            data["module_root"] = name
            license_file = self.licenses.get(name)
            data["license"] = UNKNOWN
            data["license_file"] = license_file
        return data

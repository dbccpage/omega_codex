"""
--- yaml
title: self_audit
file_name: self_audit.py
file_location: anomalon_kernel/omega_py/self_audit.py
status: Liquid
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python 3.11+
description: |
  Self-Audit Engine: Global Claim Coherence Detector applied to engine outputs.

  Computes the coboundary norm ||δσ||₁ on claims extracted from engine outputs.
  When ||δσ||₁ > 0, internal contradictions exist.

  This is the engine that audits itself — Ω(Ω).
---
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Optional

import yaml

from anomalon_kernel.domain.primitives.result import Err, Ok, Result


# ---------------------------------------------------------------------------
# Sovereign Header Schema
# ---------------------------------------------------------------------------

# Valid statuses ordered by quality (used for claim generation)
_STATUS_RANK = {
    "Diamond": 4, "Crystallized": 4, "Sovereign": 4, "Mature": 3,
    "Liquid": 2, "Partial": 1, "Goo": 0, "Coal": -1,
}


@dataclass(frozen=True, slots=True)
class SovereignHeader:
    """Parsed sovereign YAML header from a Python module docstring."""
    title: str
    file_name: str
    file_location: str = ""
    status: str = "Goo"
    invariance_level: str = "Tier 0"
    logic_system: str = ""
    substrate: str = ""
    description: str = ""
    version: str = ""

    @staticmethod
    def parse(source: str) -> Optional[SovereignHeader]:
        """Parse a sovereign header from a Python file's docstring.

        Looks for the pattern:
            \"\"\"
            --- yaml
            key: value
            ---
            \"\"\"
        """
        # Match triple-quoted docstring containing --- yaml ... ---
        m = re.search(
            r'"""[\s\n]*---\s*yaml\s*\n(.*?)\n\s*---',
            source,
            re.DOTALL,
        )
        if not m:
            return None
        try:
            data = yaml.safe_load(m.group(1))
        except yaml.YAMLError:
            return None
        if not isinstance(data, dict) or "title" not in data:
            return None
        return SovereignHeader(
            title=str(data.get("title", "")),
            file_name=str(data.get("file_name", "")),
            file_location=str(data.get("file_location", "")),
            status=str(data.get("status", "Goo")),
            invariance_level=str(data.get("invariance_level", "Tier 0")),
            logic_system=str(data.get("logic_system", "")),
            substrate=str(data.get("substrate", "")),
            description=str(data.get("description", "")),
            version=str(data.get("version", "")),
        )

    @staticmethod
    def parse_rust(source: str) -> Optional[SovereignHeader]:
        """Parse a sovereign header from a Rust file's doc comments.

        Looks for the pattern:
            //! --- yaml
            //! key: value
            //! ---
        """
        lines = source.split("\n")
        in_yaml = False
        yaml_lines: list[str] = []

        for line in lines:
            stripped = line.strip()
            # Check for //! --- yaml start
            if stripped.startswith("//!") and "--- yaml" in stripped.lower():
                in_yaml = True
                continue
            # Check for //! --- end
            if in_yaml and stripped.startswith("//!") and stripped.rstrip().endswith("---"):
                # Verify it's just "//! ---" not a continuation
                content = stripped[3:].strip()
                if content == "---":
                    break
            # Collect YAML lines
            if in_yaml and stripped.startswith("//!"):
                # Strip //! prefix and add to yaml content
                content = stripped[3:]  # Remove "//!"
                # Remove leading space if present
                if content.startswith(" "):
                    content = content[1:]
                yaml_lines.append(content)

        if not yaml_lines:
            return None

        yaml_content = "\n".join(yaml_lines)
        try:
            data = yaml.safe_load(yaml_content)
        except yaml.YAMLError:
            return None
        if not isinstance(data, dict) or "title" not in data:
            return None
        return SovereignHeader(
            title=str(data.get("title", "")),
            file_name=str(data.get("file_name", "")),
            file_location=str(data.get("file_location", "")),
            status=str(data.get("status", "Goo")),
            invariance_level=str(data.get("invariance_level", "Tier 0")),
            logic_system=str(data.get("logic_system", "")),
            substrate=str(data.get("substrate", "")),
            description=str(data.get("description", "")),
            version=str(data.get("version", "")),
        )

    @staticmethod
    def parse_any(source: str, file_suffix: str = "") -> Optional[SovereignHeader]:
        """Parse a sovereign header from any supported file type.

        Automatically detects the file type from suffix or content.
        Supports: .py (Python docstrings), .rs (Rust doc comments)
        """
        if file_suffix == ".rs" or (not file_suffix and source.strip().startswith("//!")):
            return SovereignHeader.parse_rust(source)
        # Default to Python-style parsing
        return SovereignHeader.parse(source)


def extract_claims_from_header(
    header: SovereignHeader,
    source_name: str,
    raw_content: str = "",
) -> list[Claim]:
    """Extract formal claims from a sovereign YAML header.
    
    A claim is ONLY recognized if explicitly encoded within the header:
    - structural properties (status, logic_system, invariance_level)
    - explicitly typed assertions strictly under the `omega_assertions` key.
    
    Regex scraping heuristics have been removed to preserve topological validity.
    """
    claims: list[Claim] = []
    base_id = hashlib.sha256(source_name.encode()).hexdigest()[:8]

    # Tier from invariance_level (e.g., "Tier 0" -> 0)
    tier = 0
    if header.invariance_level:
        m = re.search(r"(\d+)", header.invariance_level)
        if m:
            tier = int(m.group(1))

    # 1. Architectural: Status claim
    if header.status:
        claims.append(Claim(
            claim_id=f"hdr-status-{base_id}",
            source=source_name,
            tier=0,  # foundational metric
            content=f"{header.title}: status={header.status}",
            domain="architectural",
            confidence=1.0 if header.status in ("Diamond", "Crystallized", "Mature") else 0.7,
        ))

    # 2. Architectural: Tier claim 
    claims.append(Claim(
        claim_id=f"hdr-tier-{base_id}",
        source=source_name,
        tier=tier,
        content=f"{header.title}: invariance_level={header.invariance_level}",
        domain="architectural",
        confidence=1.0,
    ))

    # 3. Mathematical/Architectural: Logic system claim
    if header.logic_system:
        domain = "mathematical" if any(
            kw in header.logic_system.lower()
            for kw in ("category", "functor", "subobject", "sheaf")
        ) else "architectural"
        claims.append(Claim(
            claim_id=f"hdr-logic-{base_id}",
            source=source_name,
            tier=tier,
            content=f"{header.title}: logic_system={header.logic_system}",
            domain=domain,
            confidence=1.0,
        ))

    # 4. Explicit Assertions ( omega_assertions array parsed out of raw text block )
    yaml_blocks = re.findall(r'---\s*yaml\s*\n(.*?)\n\s*---', raw_content, re.DOTALL)
    for block in yaml_blocks:
        try:
            data = yaml.safe_load(block)
            if isinstance(data, dict) and "omega_assertions" in data:
                assertions = data.get("omega_assertions", [])
                if isinstance(assertions, list):
                    for ast_map in assertions:
                        statement = str(ast_map.get("statement", ""))
                        if not statement: continue
                        
                        claim_hash = hashlib.sha256(statement.encode()).hexdigest()[:8]
                        claims.append(Claim(
                            claim_id=ast_map.get("id", f"claim-{claim_hash}"),
                            source=source_name,
                            tier=int(ast_map.get("tier", 0)),
                            content=statement,
                            domain=str(ast_map.get("domain", "general")),
                            confidence=float(ast_map.get("confidence", 1.0)),
                            dependencies=ast_map.get("dependencies", [])
                        ))
        except yaml.YAMLError:
            pass

    return claims


# ---------------------------------------------------------------------------
# Claim Data Model
# ---------------------------------------------------------------------------

@dataclass
class Claim:
    """A structured assertion extracted from engine output."""
    claim_id: str
    source: str              # File path, agent name, or session ID
    tier: int                # Tier level (0-15)
    content: str             # The assertion text
    dependencies: list[str] = field(default_factory=list)  # Claim IDs this depends on
    domain: str = "general"  # mathematical, physical, architectural, general
    confidence: float = 1.0  # How certain is this claim
    timestamp: str = field(default_factory=lambda: datetime.now(timezone.utc).isoformat())

    def to_dict(self) -> dict:
        return asdict(self)

    @staticmethod
    def from_dict(d: dict) -> Claim:
        return Claim(
            claim_id=d["claim_id"],
            source=d["source"],
            tier=d["tier"],
            content=d["content"],
            dependencies=d.get("dependencies", []),
            domain=d.get("domain", "general"),
            confidence=d.get("confidence", 1.0),
            timestamp=d.get("timestamp", ""),
        )

    def content_hash(self) -> str:
        """Hash of claim content for deduplication."""
        return hashlib.sha256(self.content.encode()).hexdigest()[:16]


@dataclass
class CoboundaryEdge:
    """An edge in the coherence graph where claims may disagree."""
    claim_i: str  # Claim ID
    claim_j: str  # Claim ID
    overlap_type: str  # vertical, horizontal, cross-domain
    defect: float  # 0 = cohere, >0 = contradict
    description: str = ""  # What the contradiction is


@dataclass
class SelfAuditResult:
    """Result of a self-audit computation."""
    total_claims: int
    overlaps_checked: int
    delta_norm: float  # ||δσ||₁
    failing_edges: list[CoboundaryEdge]
    coherent_regions: list[str]
    recommendations: list[str]
    timestamp: str = field(default_factory=lambda: datetime.now(timezone.utc).isoformat())

    def to_dict(self) -> dict:
        return {
            "total_claims": self.total_claims,
            "overlaps_checked": self.overlaps_checked,
            "delta_norm": self.delta_norm,
            "failing_edges": [asdict(e) for e in self.failing_edges],
            "coherent_regions": self.coherent_regions,
            "recommendations": self.recommendations,
            "timestamp": self.timestamp,
        }

    def is_coherent(self) -> bool:
        """Returns True if ||δσ||₁ = 0 (no contradictions)."""
        return self.delta_norm == 0.0


# ---------------------------------------------------------------------------
# Claim Extraction
# ---------------------------------------------------------------------------

def extract_claims_from_python(
    file_path: Path,
    source_name: Optional[str] = None,
) -> list[Claim]:
    """Extract structured claims from a Python file's sovereign header.

    Primary extraction method for .py files. Parses the YAML header
    and generates typed claims from its fields. Falls back to empty
    list if no header is found.
    """
    if not file_path.exists():
        return []
    content = file_path.read_text(encoding="utf-8", errors="replace")
    source = source_name or str(file_path)
    header = SovereignHeader.parse(content)
    if header is None:
        return []
    return extract_claims_from_header(header, source, content)


def extract_claims_from_rust(
    file_path: Path,
    source_name: Optional[str] = None,
) -> list[Claim]:
    """Extract structured claims from a Rust file's sovereign header.

    Primary extraction method for .rs files. Parses the //! YAML header
    and generates typed claims from its fields. Falls back to empty
    list if no header is found.
    """
    if not file_path.exists():
        return []
    content = file_path.read_text(encoding="utf-8", errors="replace")
    source = source_name or str(file_path)
    header = SovereignHeader.parse_rust(content)
    if header is None:
        return []
    return extract_claims_from_header(header, source, content)


def extract_claims_from_markdown(
    file_path: Path,
    source_name: Optional[str] = None,
) -> list[Claim]:
    """Extract claims from a markdown or Python file.

    Topological constraint enforced: regex heuristic extractions removed.
    Only explicit formal properties configured over the S=142 YAML Adjunction are permitted.
    """
    if not file_path.exists():
        return []

    # Python files: use structured sovereign header extraction
    if file_path.suffix == ".py":
        return extract_claims_from_python(file_path, source_name)

    content = file_path.read_text(encoding="utf-8", errors="replace")
    source = source_name or str(file_path)
    claims = []

    # Markdown files with sovereign-style YAML frontmatter (--- yaml ... ---)
    header = SovereignHeader.parse(content)
    if header:
        claims.extend(extract_claims_from_header(header, source, content))

    return claims


def _infer_tier_from_content(text: str) -> int:
    """Infer tier level from claim content."""
    text_lower = text.lower()

    # Tier 0: Core axioms, syntax
    if any(kw in text_lower for kw in ["axiom", "syntax", "foundation", "invariant"]):
        return 0

    # Tier 1-3: Mathematical structures
    if any(kw in text_lower for kw in ["functor", "category", "morphism", "sheaf"]):
        return 3

    # Tier 4-6: Semantic content
    if any(kw in text_lower for kw in ["meaning", "semantic", "coherence"]):
        return 5

    # Tier 7+: Meta-level
    if any(kw in text_lower for kw in ["meta", "self-referential", "bootstrap"]):
        return 7

    return 3  # Default middle tier


def _infer_domain(text: str) -> str:
    """Infer domain from claim content."""
    text_lower = text.lower()

    if any(kw in text_lower for kw in ["functor", "category", "morphism", "sheaf", "topology"]):
        return "mathematical"
    if any(kw in text_lower for kw in ["quantum", "hamiltonian", "hilbert", "physics"]):
        return "physical"
    if any(kw in text_lower for kw in ["module", "class", "function", "api", "endpoint"]):
        return "architectural"

    return "general"


# ---------------------------------------------------------------------------
# Unified Module Registry (Python + Rust)
# ---------------------------------------------------------------------------

@dataclass
class ModuleEntry:
    """A module entry in the unified registry."""
    file_path: str
    title: str
    status: str
    invariance_level: str
    logic_system: str
    substrate: str  # "Python 3.11+" or "Rust"
    description: str

    def to_dict(self) -> dict:
        return asdict(self)


def build_unified_registry(root_path: Path) -> list[ModuleEntry]:
    """Build a unified registry from Python and Rust sovereign headers.

    Scans:
    - anomalon_kernel/omega_py/*.py (Python)
    - anomalon_kernel/omega_core/src/**/*.rs (Rust)
    - anomalon_kernel/application/engines/**/*.py (Python)
    - anomalon_kernel/domain/**/*.py (Python)

    Returns a list of ModuleEntry with metadata from each file's header.
    """
    entries: list[ModuleEntry] = []

    # Python: omega_py
    omega_py_dir = root_path / "anomalon_kernel" / "omega_py"
    if omega_py_dir.exists():
        for py_file in omega_py_dir.rglob("*.py"):
            if py_file.name == "__init__.py":
                continue
            content = py_file.read_text(encoding="utf-8", errors="replace")
            header = SovereignHeader.parse(content)
            if header:
                entries.append(ModuleEntry(
                    file_path=str(py_file.relative_to(root_path)),
                    title=header.title,
                    status=header.status,
                    invariance_level=header.invariance_level,
                    logic_system=header.logic_system,
                    substrate=header.substrate or "Python",
                    description=header.description,
                ))

    # Python: application/engines
    engines_dir = root_path / "anomalon_kernel" / "application" / "engines"
    if engines_dir.exists():
        for py_file in engines_dir.rglob("*.py"):
            if py_file.name == "__init__.py":
                continue
            content = py_file.read_text(encoding="utf-8", errors="replace")
            header = SovereignHeader.parse(content)
            if header:
                entries.append(ModuleEntry(
                    file_path=str(py_file.relative_to(root_path)),
                    title=header.title,
                    status=header.status,
                    invariance_level=header.invariance_level,
                    logic_system=header.logic_system,
                    substrate=header.substrate or "Python",
                    description=header.description,
                ))

    # Python: domain
    domain_dir = root_path / "anomalon_kernel" / "domain"
    if domain_dir.exists():
        for py_file in domain_dir.rglob("*.py"):
            if py_file.name == "__init__.py":
                continue
            content = py_file.read_text(encoding="utf-8", errors="replace")
            header = SovereignHeader.parse(content)
            if header:
                entries.append(ModuleEntry(
                    file_path=str(py_file.relative_to(root_path)),
                    title=header.title,
                    status=header.status,
                    invariance_level=header.invariance_level,
                    logic_system=header.logic_system,
                    substrate=header.substrate or "Python",
                    description=header.description,
                ))

    # Rust: omega_core/src
    omega_core_dir = root_path / "anomalon_kernel" / "omega_core" / "src"
    if omega_core_dir.exists():
        for rs_file in omega_core_dir.rglob("*.rs"):
            content = rs_file.read_text(encoding="utf-8", errors="replace")
            header = SovereignHeader.parse_rust(content)
            if header:
                entries.append(ModuleEntry(
                    file_path=str(rs_file.relative_to(root_path)),
                    title=header.title,
                    status=header.status,
                    invariance_level=header.invariance_level,
                    logic_system=header.logic_system,
                    substrate=header.substrate or "Rust",
                    description=header.description,
                ))

    return entries


def registry_to_json(entries: list[ModuleEntry]) -> str:
    """Export the unified registry to JSON."""
    return json.dumps([e.to_dict() for e in entries], indent=2)


def registry_summary(entries: list[ModuleEntry]) -> dict:
    """Generate a summary of the unified registry.

    Returns counts by status, tier, and substrate.
    """
    by_status: dict[str, int] = {}
    by_tier: dict[str, int] = {}
    by_substrate: dict[str, int] = {}

    for e in entries:
        by_status[e.status] = by_status.get(e.status, 0) + 1
        by_tier[e.invariance_level] = by_tier.get(e.invariance_level, 0) + 1
        by_substrate[e.substrate] = by_substrate.get(e.substrate, 0) + 1

    return {
        "total_modules": len(entries),
        "by_status": dict(sorted(by_status.items())),
        "by_tier": dict(sorted(by_tier.items())),
        "by_substrate": dict(sorted(by_substrate.items())),
    }


# ---------------------------------------------------------------------------
# Coboundary Computation
# ---------------------------------------------------------------------------

def compute_coboundary(claim_i: Claim, claim_j: Claim) -> CoboundaryEdge:
    """Compute the coboundary (disagreement) between two claims.

    Returns CoboundaryEdge with defect = 0 if claims cohere, >0 if they contradict.

    Contradiction detection:
    1. Direct negation: "X is true" vs "X is false"
    2. Domain mismatch: Same object, different domain interpretations
    3. Tier violation: Higher tier contradicts lower tier foundation
    4. Confidence gap: Same claim with very different confidence
    """
    # Determine overlap type
    if claim_i.tier != claim_j.tier:
        overlap_type = "vertical"
    elif claim_i.domain != claim_j.domain:
        overlap_type = "cross-domain"
    else:
        overlap_type = "horizontal"

    defect = 0.0
    description = ""

    # Check for direct negation patterns
    negation_pairs = [
        ("is not", "is"),
        ("does not", "does"),
        ("cannot", "can"),
        ("NO", "YES"),
        ("false", "true"),
        ("Coal", "Diamond"),
        ("Goo", "Diamond"),
    ]

    content_i = claim_i.content.lower()
    content_j = claim_j.content.lower()

    for neg, pos in negation_pairs:
        if neg in content_i and pos in content_j:
            defect += 1.0
            description = f"Negation detected: '{neg}' vs '{pos}'"
            break
        if pos in content_i and neg in content_j:
            defect += 1.0
            description = f"Negation detected: '{pos}' vs '{neg}'"
            break

    # Check tier violation
    if overlap_type == "vertical":
        # Higher tier cannot contradict lower tier
        higher = claim_i if claim_i.tier > claim_j.tier else claim_j
        lower = claim_j if claim_i.tier > claim_j.tier else claim_i

        # If lower tier has higher confidence and they seem to disagree
        if lower.confidence > higher.confidence + 0.3 and defect > 0:
            defect += 0.5
            description += f" | Tier violation: T{lower.tier} (conf={lower.confidence:.2f}) vs T{higher.tier}"

    # Check for semantic overlap but different conclusions
    shared_keywords = _extract_keywords(content_i) & _extract_keywords(content_j)
    if len(shared_keywords) > 2:
        # Claims discuss same topic
        if defect == 0:
            # They might still disagree in subtle ways
            # Use simple heuristic: opposite sentiment words
            positive = {"yes", "true", "correct", "valid", "diamond", "works", "complete"}
            negative = {"no", "false", "incorrect", "invalid", "coal", "fails", "incomplete"}

            i_positive = bool(positive & _extract_keywords(content_i))
            i_negative = bool(negative & _extract_keywords(content_i))
            j_positive = bool(positive & _extract_keywords(content_j))
            j_negative = bool(negative & _extract_keywords(content_j))

            if (i_positive and j_negative) or (i_negative and j_positive):
                defect += 0.7
                description = f"Sentiment contradiction on shared topic: {shared_keywords}"

    return CoboundaryEdge(
        claim_i=claim_i.claim_id,
        claim_j=claim_j.claim_id,
        overlap_type=overlap_type,
        defect=defect,
        description=description,
    )


def _extract_keywords(text: str) -> set[str]:
    """Extract significant keywords from text."""
    # Simple tokenization and filtering
    words = re.findall(r'\b[a-z]{3,}\b', text.lower())
    stopwords = {"the", "and", "for", "with", "this", "that", "from", "are", "was", "were", "been"}
    return set(words) - stopwords


# ---------------------------------------------------------------------------
# Coboundary Norm Computation
# ---------------------------------------------------------------------------

def compute_delta_norm(claims: list[Claim]) -> SelfAuditResult:
    """Compute the coboundary norm ||δσ||₁ over a set of claims.

    This is the main self-audit function. It:
    1. Identifies all overlapping claim pairs
    2. Computes coboundary for each overlap
    3. Sums defects to get ||δσ||₁
    4. Reports failing edges and recommendations

    Returns SelfAuditResult with full audit data.
    """
    if not claims:
        return SelfAuditResult(
            total_claims=0,
            overlaps_checked=0,
            delta_norm=0.0,
            failing_edges=[],
            coherent_regions=["No claims to audit"],
            recommendations=[],
        )

    # Build overlap pairs
    overlaps: list[tuple[Claim, Claim]] = []

    # Vertical overlaps: different tiers
    tiers = sorted(set(c.tier for c in claims))
    for i, tier_i in enumerate(tiers):
        for tier_j in tiers[i+1:]:
            claims_i = [c for c in claims if c.tier == tier_i]
            claims_j = [c for c in claims if c.tier == tier_j]
            for ci in claims_i:
                for cj in claims_j:
                    overlaps.append((ci, cj))

    # Horizontal overlaps: same tier, same domain
    for tier in tiers:
        tier_claims = [c for c in claims if c.tier == tier]
        for i, ci in enumerate(tier_claims):
            for cj in tier_claims[i+1:]:
                if ci.domain == cj.domain:
                    overlaps.append((ci, cj))

    # Cross-domain overlaps: same tier, different domains but shared keywords
    for tier in tiers:
        tier_claims = [c for c in claims if c.tier == tier]
        for i, ci in enumerate(tier_claims):
            for cj in tier_claims[i+1:]:
                if ci.domain != cj.domain:
                    ki = _extract_keywords(ci.content)
                    kj = _extract_keywords(cj.content)
                    if len(ki & kj) > 2:
                        overlaps.append((ci, cj))

    # Compute coboundaries
    edges = []
    total_defect = 0.0

    for ci, cj in overlaps:
        edge = compute_coboundary(ci, cj)
        if edge.defect > 0:
            edges.append(edge)
            total_defect += edge.defect

    # Identify coherent regions (tiers with no internal failures)
    coherent_regions = []
    for tier in tiers:
        tier_edges = [e for e in edges if any(
            claims[int(e.claim_i.split("-")[1], 16) % len(claims)].tier == tier
            for _ in [1]  # Hacky way to check
        )]
        if not tier_edges:
            coherent_regions.append(f"Tier {tier}")

    # Generate recommendations
    recommendations = []
    if edges:
        # Sort by defect magnitude
        sorted_edges = sorted(edges, key=lambda e: e.defect, reverse=True)
        for edge in sorted_edges[:5]:  # Top 5 issues
            recommendations.append(
                f"Resolve {edge.overlap_type} conflict between "
                f"{edge.claim_i} and {edge.claim_j}: {edge.description}"
            )
    else:
        recommendations.append("No contradictions detected. Claims glue globally.")

    return SelfAuditResult(
        total_claims=len(claims),
        overlaps_checked=len(overlaps),
        delta_norm=total_defect,
        failing_edges=edges,
        coherent_regions=coherent_regions if coherent_regions else ["None identified"],
        recommendations=recommendations,
    )


# ---------------------------------------------------------------------------
# High-Level Audit Functions
# ---------------------------------------------------------------------------

def audit_directory(
    directory: Path,
    pattern: str = "*.md",
) -> SelfAuditResult:
    """Run self-audit on all markdown files in a directory."""
    all_claims = []

    for file_path in directory.rglob(pattern):
        claims = extract_claims_from_markdown(file_path)
        all_claims.extend(claims)

    return compute_delta_norm(all_claims)


def audit_omega_outputs(root_path: Path) -> SelfAuditResult:
    """Audit Omega Engine's own classification outputs.

    Extracts claims from:
    - Phase documents (FSP phases)
    - Architecture docs (omega engine architecture)
    - Omega Engine Python source (sovereign headers in omega_py/)
    - Hardened lambdas (sovereign headers in hardened_lambdas/)
    - Omega Core Rust source (sovereign headers in omega_core/src/)
    """
    claims = []

    # Extract from phase docs
    phase_dir = root_path / "anomalon_kernel" / "docs" / "reference" / "fsp" / "phases"
    if phase_dir.exists():
        for phase_file in phase_dir.glob("*.md"):
            claims.extend(extract_claims_from_markdown(phase_file, f"phase:{phase_file.name}"))

    # Extract from architecture docs
    arch_dir = root_path / "anomalon_kernel" / "docs" / "reference" / "architecture"
    if arch_dir.exists():
        for arch_file in arch_dir.rglob("*.md"):
            claims.extend(extract_claims_from_markdown(arch_file, f"arch:{arch_file.name}"))

    # Extract from omega engine Python source (sovereign YAML headers)
    omega_py_dir = root_path / "anomalon_kernel" / "omega_py"
    if omega_py_dir.exists():
        for py_file in omega_py_dir.rglob("*.py"):
            claims.extend(extract_claims_from_python(py_file, f"engine:{py_file.name}"))

    # Extract from hardened lambdas (sovereign YAML headers)
    lambdas_dir = (
        root_path / "anomalon_kernel" / "application" / "engines" / "hardened_lambdas"
    )
    if lambdas_dir.exists():
        for py_file in lambdas_dir.glob("*.py"):
            if py_file.name == "__init__.py":
                continue
            claims.extend(extract_claims_from_python(py_file, f"lambda:{py_file.name}"))

    # Extract from omega core Rust source (sovereign YAML headers //! --- yaml)
    omega_core_dir = root_path / "anomalon_kernel" / "omega_core" / "src"
    if omega_core_dir.exists():
        for rs_file in omega_core_dir.rglob("*.rs"):
            claims.extend(extract_claims_from_rust(rs_file, f"rust:{rs_file.name}"))

    return compute_delta_norm(claims)


def generate_report(result: SelfAuditResult) -> str:
    """Generate a markdown report from audit results."""
    lines = [
        "# Self-Audit Report",
        f"",
        f"**Timestamp:** {result.timestamp}",
        f"",
        "## Coherence Summary",
        f"",
        f"- **Total claims analyzed:** {result.total_claims}",
        f"- **Overlaps checked:** {result.overlaps_checked}",
        f"- **Gluing defect ||δσ||₁:** {result.delta_norm:.2f}",
        f"- **Status:** {'✓ COHERENT' if result.is_coherent() else '✗ INCOHERENT'}",
        f"",
    ]

    if result.failing_edges:
        lines.append("## Failures Detected")
        lines.append("")
        for i, edge in enumerate(result.failing_edges[:10], 1):
            lines.append(f"### Failure {i}: {edge.claim_i} <-> {edge.claim_j}")
            lines.append(f"- **Type:** {edge.overlap_type}")
            lines.append(f"- **Defect magnitude:** {edge.defect:.2f}")
            lines.append(f"- **Description:** {edge.description}")
            lines.append("")

    lines.append("## Coherent Regions")
    lines.append("")
    for region in result.coherent_regions:
        lines.append(f"- {region}")
    lines.append("")

    lines.append("## Recommendations")
    lines.append("")
    for rec in result.recommendations:
        lines.append(f"- {rec}")

    lines.append("")
    lines.append("---")
    lines.append("*Generated by `/self-audit` — the engine that audits itself.*")

    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Scoped Audits
# ---------------------------------------------------------------------------

def audit_sprint(sprint_dir: Path) -> SelfAuditResult:
    """Audit a single sprint directory for claim coherence.

    Extracts claims from planning docs, artifacts, and retrospective.
    """
    claims: list[Claim] = []
    source = f"sprint:{sprint_dir.name}"

    # Planning docs
    planning_dir = sprint_dir / "0_planning"
    if planning_dir.exists():
        for md in planning_dir.glob("*.md"):
            claims.extend(extract_claims_from_markdown(md, f"{source}/planning/{md.name}"))

    # Artifacts
    artifacts_dir = sprint_dir / "2_artifacts"
    if artifacts_dir.exists():
        for md in artifacts_dir.rglob("*.md"):
            claims.extend(extract_claims_from_markdown(md, f"{source}/artifacts/{md.name}"))

    # Retrospective
    retro = sprint_dir / "retrospective.md"
    if retro.exists():
        claims.extend(extract_claims_from_markdown(retro, f"{source}/retrospective"))

    # Issues
    issues_dir = sprint_dir / "1_issues"
    if issues_dir.exists():
        for md in issues_dir.glob("*.md"):
            claims.extend(extract_claims_from_markdown(md, f"{source}/issues/{md.name}"))

    return compute_delta_norm(claims)


def audit_agents(agents_dir: Path) -> SelfAuditResult:
    """Audit agent definitions for claim coherence.

    Extracts claims from all agent markdown files and checks for
    contradictions across agent descriptions.
    """
    claims: list[Claim] = []

    if not agents_dir.exists():
        return compute_delta_norm(claims)

    for md in agents_dir.rglob("*.md"):
        claims.extend(extract_claims_from_markdown(md, f"agent:{md.stem}"))

    return compute_delta_norm(claims)


def audit_full(root_path: Path) -> dict:
    """Run all audit scopes and aggregate results.

    Scopes: engine (omega_of_omega), most recent sprint, agents.
    Returns a dict with per-scope results and aggregate delta norm.
    """
    results: dict[str, SelfAuditResult | dict] = {}

    # Engine self-audit (omega outputs)
    engine_result = audit_omega_outputs(root_path)
    results["engine"] = engine_result

    # Most recent sprint
    sprints_dir = root_path / "anomalon_kernel" / ".sprints"
    if sprints_dir.exists():
        sprint_dirs = sorted(
            [d for d in sprints_dir.iterdir()
             if d.is_dir() and not d.name.startswith("0")
             and not d.name == "backlog"],
            key=lambda p: p.name,
        )
        if sprint_dirs:
            latest = sprint_dirs[-1]
            sprint_result = audit_sprint(latest)
            results["sprint"] = sprint_result
            results["sprint_name"] = latest.name

    # Agents
    agents_dir = root_path / "anomalon_kernel" / ".agents"
    if agents_dir.exists():
        agents_result = audit_agents(agents_dir)
        results["agents"] = agents_result

    # Aggregate delta norm across all scopes
    total_delta = 0.0
    total_claims = 0
    for key, val in results.items():
        if isinstance(val, SelfAuditResult):
            total_delta += val.delta_norm
            total_claims += val.total_claims

    results["aggregate_delta_norm"] = total_delta
    results["aggregate_claims"] = total_claims
    results["aggregate_coherent"] = total_delta == 0.0

    return results


# ---------------------------------------------------------------------------
# Repair Target Generation (Feedback Loop)
# ---------------------------------------------------------------------------

@dataclass
class RepairTarget:
    """A file identified for repair by the Forge pipeline."""
    file_path: str
    violation_summary: str
    violation_count: int
    worst_severity: str


def generate_repair_targets(
    omega_result: dict,
    *,
    min_severity: str = "WARNING",
) -> list[RepairTarget]:
    """Map omega_of_omega() output to Forge repair targets.

    Examines the violation details from a self-observation run and produces
    a list of RepairTarget objects for files with Coal/Goo violations.

    Args:
        omega_result: Output from omega_of_omega().
        min_severity: Minimum severity to include (INFO, WARNING, ERROR).

    Returns:
        List of RepairTarget sorted by violation count (worst first).
    """
    severity_rank = {"INFO": 0, "WARNING": 1, "ERROR": 2, "CRITICAL": 3}
    min_rank = severity_rank.get(min_severity, 1)

    # Group violations by file
    violations_by_file: dict[str, list[dict]] = {}
    for v in omega_result.get("omega_self_violation_details", []):
        rank = severity_rank.get(v.get("severity", "INFO"), 0)
        if rank >= min_rank:
            fp = v.get("file_path", "unknown")
            violations_by_file.setdefault(fp, []).append(v)

    targets = []
    for fp, violations in violations_by_file.items():
        severities = [v.get("severity", "INFO") for v in violations]
        worst = max(severities, key=lambda s: severity_rank.get(s, 0))
        summary_parts = []
        for v in violations[:5]:
            rule = v.get("rule_id", "?")
            msg = v.get("message", "")[:60]
            summary_parts.append(f"[{rule}] {msg}")
        summary = "; ".join(summary_parts)
        if len(violations) > 5:
            summary += f" (+{len(violations) - 5} more)"

        targets.append(RepairTarget(
            file_path=fp,
            violation_summary=summary,
            violation_count=len(violations),
            worst_severity=worst,
        ))

    targets.sort(key=lambda t: t.violation_count, reverse=True)
    return targets


# ---------------------------------------------------------------------------
# Immune System Gate: TowerEndofunctor Filter (Python-side)
# ---------------------------------------------------------------------------

_MECHANICAL_RULES = frozenset({
    "OMEGA001", "OMEGA002", "OMEGA003", "OMEGA004", "OMEGA005",
    "OMEGA006", "OMEGA007", "OMEGA008", "OMEGA009", "OMEGA010",
    "Ω001", "Ω002", "Ω003", "Ω004", "Ω005",
    "Ω006", "Ω007", "Ω008", "Ω009", "Ω010",
})


def _is_preserving(violation: dict) -> bool:
    """Determine if a violation fix is classification-preserving.

    A fix is preserving (mechanical, safe to auto-apply) when:
    - It is auto_fixable
    - It targets a single file (local change)
    - It does not alter exports, interfaces, or cross-module contracts
    """
    if violation.get("auto_fixable"):
        return True
    # Known omega rules with mechanical fixes are preserving
    rule_id = violation.get("rule_id", "")
    if rule_id in _MECHANICAL_RULES and violation.get("suggested_fix"):
        return True
    return False


def filter_preserving_rewrites(
    targets: list[RepairTarget],
    violations_by_file: dict[str, list[dict]],
) -> tuple[list[RepairTarget], list[RepairTarget]]:
    """Immune system gate: split targets into preserving and non-preserving.

    Classification-preserving = local, auto-fixable, doesn't change
    exports/interfaces. These can be applied mechanically.

    Non-preserving = architectural change, cross-file impact, or
    manual judgment needed. These go to the Forge (LLM rewrite).

    Returns:
        (mechanical_targets, forge_targets)
    """
    mechanical: list[RepairTarget] = []
    forge: list[RepairTarget] = []

    for target in targets:
        file_violations = violations_by_file.get(target.file_path, [])
        preserving_count = sum(1 for v in file_violations if _is_preserving(v))
        total = len(file_violations) if file_violations else target.violation_count

        if total > 0 and preserving_count == total:
            # All violations in this file are mechanical
            mechanical.append(target)
        elif preserving_count > 0:
            # Mixed: some mechanical, some not -> send to Forge
            # (Forge can handle the whole file coherently)
            forge.append(target)
        else:
            # All non-preserving -> Forge
            forge.append(target)

    return mechanical, forge


# ---------------------------------------------------------------------------
# Omega(Omega) Self-Observation
# ---------------------------------------------------------------------------

def omega_of_omega(root_path: Path) -> dict:
    """Run Ω(Ω): The engine classifies its own classification code.

    This is the autopoiesis seed — the engine observes itself observing.

    Steps:
    1. Import and run OmegaEngine on omega_py/ directory
    2. Extract the verdict for omega_engine itself
    3. Run self-audit on the engine's outputs
    4. Return combined self-observation result

    The key insight: if Ω(Ω) produces Coal/Goo, the engine's own
    classification machinery has problems it should detect.
    """
    from anomalon_kernel.omega_py.omega_engine import OmegaEngine

    # Step 1: Run Omega on its own source code
    omega_py_path = root_path / "anomalon_kernel" / "omega_py"
    engine = OmegaEngine(omega_py_path)
    classification = engine.classify()

    # Step 2: Extract self-verdict
    self_verdict = classification.verdict.value
    self_violations = [v for v in classification.violations
                       if "omega_engine" in v.get("file_path", "").lower()
                       or "self_audit" in v.get("file_path", "").lower()]

    # Step 3: Run self-audit on documentation
    audit_result = audit_omega_outputs(root_path)

    # Step 4: Combine results into self-observation report
    return {
        "omega_self_verdict": self_verdict,
        "omega_self_violations": len(self_violations),
        "omega_self_violation_details": self_violations[:10],
        "audit_delta_norm": audit_result.delta_norm,
        "audit_coherent": audit_result.is_coherent(),
        "audit_failing_edges": len(audit_result.failing_edges),
        "total_claims": audit_result.total_claims,
        "autopoiesis_gap": _compute_autopoiesis_gap(
            self_verdict, audit_result.delta_norm
        ),
        "bootstrap_status": _assess_bootstrap_status(
            self_verdict, audit_result.is_coherent()
        ),
    }


def _compute_autopoiesis_gap(verdict: str, delta_norm: float) -> float:
    """Compute how far we are from Ω(Ω) = Ω.

    Autopoiesis requires:
    - Self-observation (Ω applied to Ω) ✓ (we're doing this)
    - Coherent output (delta_norm = 0)
    - Diamond verdict on own code

    Gap = 0 means true autopoiesis.
    Gap > 0 means we're that far from closure.
    """
    verdict_penalty = {
        "Diamond": 0.0,
        "Sovereign": 0.0,  # Even better
        "Goo": 0.5,
        "Coal": 1.0,
    }.get(verdict, 1.0)

    # Normalize delta_norm to [0, 1] range
    coherence_penalty = min(1.0, delta_norm / 100.0)

    # Gap is weighted combination
    return 0.6 * verdict_penalty + 0.4 * coherence_penalty


def _assess_bootstrap_status(verdict: str, is_coherent: bool) -> str:
    """Assess the bootstrap status of the engine.

    Returns a status string describing how close we are to autopoiesis.
    """
    if verdict == "Diamond" and is_coherent:
        return "CLOSED: Engine is self-coherent (Omega(Omega) = Omega approached)"
    elif verdict == "Diamond":
        return "PARTIAL: Engine code is Diamond but documentation has contradictions"
    elif is_coherent:
        return "PARTIAL: Documentation is coherent but engine code has violations"
    else:
        return "OPEN: Both engine code and documentation need work"


def print_omega_omega_report(result: dict) -> None:
    """Print the Omega(Omega) self-observation report."""
    print()
    print("=" * 60)
    print("OMEGA(OMEGA) SELF-OBSERVATION REPORT")
    print("The engine classifying its own classification")
    print("=" * 60)
    print()
    print("1. SELF-CLASSIFICATION (Omega on omega_py/)")
    print(f"   Verdict: {result['omega_self_verdict']}")
    print(f"   Self-violations: {result['omega_self_violations']}")
    if result['omega_self_violation_details']:
        print("   Top violations:")
        for v in result['omega_self_violation_details'][:3]:
            rule = v.get('rule_id', '?').replace('\u03a9', 'O')
            print(f"     [{rule}] {v.get('message', '')[:60]}")
    print()
    print("2. SELF-AUDIT (Documentation coherence)")
    print(f"   Claims analyzed: {result['total_claims']}")
    print(f"   ||delta||_1: {result['audit_delta_norm']:.2f}")
    print(f"   Coherent: {'YES' if result['audit_coherent'] else 'NO'}")
    print(f"   Failing edges: {result['audit_failing_edges']}")
    print()
    print("3. AUTOPOIESIS ASSESSMENT")
    print(f"   Gap to closure: {result['autopoiesis_gap']:.2f}")
    print(f"   Bootstrap status: {result['bootstrap_status']}")
    print()
    print("=" * 60)


# ---------------------------------------------------------------------------
# CLI Interface
# ---------------------------------------------------------------------------

def _print_audit_result(label: str, result: SelfAuditResult) -> None:
    """Print a formatted audit result."""
    print(f"\n  [{label}]")
    print(f"    Claims: {result.total_claims}")
    print(f"    Overlaps checked: {result.overlaps_checked}")
    print(f"    ||delta||_1: {result.delta_norm:.2f}")
    status = "COHERENT" if result.is_coherent() else "INCOHERENT"
    print(f"    Status: {status}")
    if result.failing_edges:
        for edge in result.failing_edges[:3]:
            print(f"      [{edge.overlap_type}] {edge.claim_i} <-> {edge.claim_j}")
            print(f"        {edge.description}")


if __name__ == "__main__":
    import sys

    root = Path(__file__).parent.parent.parent
    args = sys.argv[1:]

    command = args[0] if args else ""

    if command == "sprint":
        # Audit a sprint directory
        sprint_arg = args[1] if len(args) > 1 else ""
        if sprint_arg:
            sprint_path = Path(sprint_arg)
            if not sprint_path.is_absolute():
                sprint_path = root / "anomalon_kernel" / ".sprints" / sprint_arg
        else:
            # Find most recent sprint
            sprints_dir = root / "anomalon_kernel" / ".sprints"
            sprint_dirs = sorted(
                [d for d in sprints_dir.iterdir()
                 if d.is_dir() and not d.name.startswith("0")
                 and not d.name == "backlog"],
                key=lambda p: p.name,
            ) if sprints_dir.exists() else []
            sprint_path = sprint_dirs[-1] if sprint_dirs else Path(".")

        print(f"Self-Audit: Sprint {sprint_path.name}")
        print("=" * 50)
        result = audit_sprint(sprint_path)
        _print_audit_result("sprint", result)
        print()
        for rec in result.recommendations[:5]:
            print(f"  - {rec}")

    elif command == "agents":
        # Audit agent definitions
        agents_dir = root / "anomalon_kernel" / ".agents"
        print(f"Self-Audit: Agents ({agents_dir})")
        print("=" * 50)
        result = audit_agents(agents_dir)
        _print_audit_result("agents", result)
        print()
        for rec in result.recommendations[:5]:
            print(f"  - {rec}")

    elif command == "registry":
        # Build and display unified module registry
        print("Unified Module Registry (Python + Rust)")
        print("=" * 50)
        entries = build_unified_registry(root)
        summary = registry_summary(entries)

        print(f"\nTotal modules: {summary['total_modules']}")
        print("\nBy Status:")
        for status, count in sorted(summary['by_status'].items(), key=lambda x: -x[1]):
            print(f"  {status}: {count}")
        print("\nBy Substrate:")
        for substrate, count in sorted(summary['by_substrate'].items(), key=lambda x: -x[1]):
            print(f"  {substrate}: {count}")
        print("\nBy Tier:")
        for tier, count in sorted(summary['by_tier'].items()):
            print(f"  {tier}: {count}")

        # Export to JSON if --json flag
        if "--json" in args:
            output_path = root / "anomalon_kernel" / ".intelligence" / "unified_registry.json"
            output_path.parent.mkdir(parents=True, exist_ok=True)
            output_path.write_text(registry_to_json(entries))
            print(f"\nRegistry exported to: {output_path}")

    elif command == "full":
        # Full audit across all scopes
        print("Self-Audit: Full (engine + sprint + agents)")
        print("=" * 50)
        full = audit_full(root)

        if isinstance(full.get("engine"), SelfAuditResult):
            _print_audit_result("engine", full["engine"])
        if isinstance(full.get("sprint"), SelfAuditResult):
            _print_audit_result(f"sprint:{full.get('sprint_name', '?')}", full["sprint"])
        if isinstance(full.get("agents"), SelfAuditResult):
            _print_audit_result("agents", full["agents"])

        print()
        print(f"  Aggregate ||delta||_1: {full['aggregate_delta_norm']:.2f}")
        print(f"  Aggregate claims: {full['aggregate_claims']}")
        status = "COHERENT" if full["aggregate_coherent"] else "INCOHERENT"
        print(f"  Aggregate status: {status}")

    elif "--omega-omega" in args or "-o" in args or command == "omega":
        # Run Omega(Omega) self-observation
        print("Running Omega(Omega) self-observation...")
        print("(Engine classifying its own classification)")
        print()
        try:
            result = omega_of_omega(root)
            print_omega_omega_report(result)
        except Exception as e:
            print(f"Error running Omega(Omega): {e}")
            import traceback
            traceback.print_exc()
    else:
        # Standard self-audit (default)
        print("Self-Audit: Global Claim Coherence Detector")
        print("=" * 50)
        print()
        print("Commands: sprint [dir], agents, full, omega (or --omega-omega)")
        print()

        # Run audit on Omega Engine outputs
        result = audit_omega_outputs(root)

        print(f"Claims analyzed: {result.total_claims}")
        print(f"Overlaps checked: {result.overlaps_checked}")
        print(f"Gluing defect ||delta||_1: {result.delta_norm:.2f}")
        print()

        if result.is_coherent():
            print("OK COHERENT: All claims glue globally")
        else:
            print(f"FAIL INCOHERENT: {len(result.failing_edges)} contradictions detected")
            print()
            for edge in result.failing_edges[:5]:
                print(f"  [{edge.overlap_type}] {edge.claim_i} <-> {edge.claim_j}")
                print(f"    Defect: {edge.defect:.2f} -- {edge.description}")

        print()
        print("Recommendations:")
        for rec in result.recommendations[:5]:
            print(f"  - {rec}")

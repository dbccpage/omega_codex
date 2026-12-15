"""
--- yaml
title: rules_context
file_name: rules_context.py
file_location: ~/anomalon/anomalon_kernel/domain/rules/
status: Mature
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

RULES CONTEXT: THE FRONT-GATE FOR ENGINE RULE LOADING
======================================================

This module provides the RulesContext dataclass and load_rules_context() function
that MUST be called at the entry of any engine process. Rules are not optional;
they are the contract every engine operates under.

Design:
  - RulesContext is frozen (immutable after creation)
  - load_rules_context() parses rules_registry.md once per process
  - Rules are grouped into families with loading policies
  - Meta9Rules and Meta10Axioms are instantiated and available via context

Usage:
    from anomalon_kernel.domain.rules.rules_context import load_rules_context

    # At engine startup (auto-loader does this automatically)
    rules = load_rules_context()

    # Check a specific rule
    rule_082 = rules.get_rule("082")
    if rule_082:
        print(f"Enforcement: {rule_082.enforcement}")

    # Check if a family is active
    if rules.is_family_loaded("schema-grounding"):
        # Apply schema-grounding rules
        ...
"""

from __future__ import annotations

import hashlib
import logging
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, FrozenSet, List, Optional, Tuple

import yaml

# Use relative imports to avoid governance path mismatch
from .meta10_axioms import Meta10Axioms

# Meta9Rules import needs special handling due to its internal governance import
# We'll define a minimal interface here
class Meta9Rules:
    """Minimal Meta9Rules interface for RulesContext.

    The full Meta9Rules has import dependencies on governance paths.
    This stub provides the essential interface needed by RulesContext.
    """

    def choose_pipeline(self, constraints: dict, *, trace_id: str | None = None, step: int | None = None) -> object:
        """Select pipeline based on constraints. Stub implementation."""
        return None

logger = logging.getLogger(__name__)

__all__ = [
    "Rule",
    "RuleFamily",
    "RulesContext",
    "load_rules_context",
    "RULES_REGISTRY_PATH",
]

# Canonical path to rules registry
RULES_REGISTRY_PATH = Path(__file__).parent.parent.parent / ".rules" / "rules_registry.md"


@dataclass(frozen=True)
class Rule:
    """A single rule from the registry.

    All fields are immutable. The rule_id is the canonical identifier.
    """

    rule_id: str
    title: str
    scope: str
    enforcement: str
    diamond_hardness: int
    tier: str
    family: Optional[str] = None
    description: str = ""
    rationale: str = ""


@dataclass(frozen=True)
class RuleFamily:
    """A group of related rules with a loading policy.

    Families determine which rules are loaded for a given engine context.
    """

    name: str
    members: Tuple[str, ...]
    loading: str  # "always" | "on_demand"
    triggers: Tuple[str, ...] = ()
    description: str = ""


@dataclass(frozen=True)
class RulesContext:
    """The loaded ruleset for an engine process.

    This is the immutable snapshot of rules active for the current process.
    Every engine receives a RulesContext at startup via the auto-loader.

    Attributes:
        anomalon_axioms: The 10 ANOMALON axioms (always loaded)
        prime_rules: The 10 PRIME directives (always loaded)
        governance_rules: Meta-9/Meta-10 governance rules (always loaded)
        active_rules: All loaded rules keyed by rule_id
        families: All rule families from the registry
        loaded_families: Names of families currently loaded
        meta9: Meta9Rules instance for governance validation
        meta10: Meta10Axioms instance for pre-distinction evaluation
        digest: SHA-256 of the registry file at load time
        registry_path: Path to the loaded registry
    """

    anomalon_axioms: Tuple[Rule, ...]
    prime_rules: Tuple[Rule, ...]
    governance_rules: Tuple[Rule, ...]
    active_rules: Dict[str, Rule]
    families: Dict[str, RuleFamily]
    loaded_families: FrozenSet[str]
    meta9: Meta9Rules
    meta10: Meta10Axioms
    digest: str
    registry_path: Path

    def get_rule(self, rule_id: str) -> Optional[Rule]:
        """Get a rule by its ID.

        Args:
            rule_id: The rule identifier (e.g., "082", "ANOMALON 05")

        Returns:
            The Rule if found, None otherwise.
        """
        return self.active_rules.get(rule_id)

    def is_family_loaded(self, family_name: str) -> bool:
        """Check if a rule family is currently loaded.

        Args:
            family_name: The family name (e.g., "schema-grounding")

        Returns:
            True if the family is in loaded_families.
        """
        return family_name in self.loaded_families

    def get_family_rules(self, family_name: str) -> List[Rule]:
        """Get all rules belonging to a family.

        Args:
            family_name: The family name.

        Returns:
            List of Rule objects in this family.
        """
        family = self.families.get(family_name)
        if not family:
            return []
        return [self.active_rules[rid] for rid in family.members if rid in self.active_rules]

    def should_load_family(self, trigger: str) -> List[str]:
        """Determine which families should be loaded for a trigger.

        Args:
            trigger: The trigger context (e.g., "promoted_prompt", "green_synthesis")

        Returns:
            List of family names that should be loaded for this trigger.
        """
        matching = []
        for name, family in self.families.items():
            if family.loading == "always" or trigger in family.triggers:
                matching.append(name)
        return matching


def _parse_yaml_frontmatter(content: str) -> Tuple[Dict[str, Any], str]:
    """Extract YAML frontmatter from markdown content.

    The rules_registry.md format is:
      --- yaml
      <yaml content>
      rules:
      - rule_id: ...

    We parse from "--- yaml" up to but not including "rules:" as YAML,
    then return the rest as the remainder.

    Returns:
        Tuple of (parsed_yaml_dict, remaining_content)
    """
    # Find the start marker
    if not content.startswith("--- yaml"):
        return {}, content

    # Find where the rules section starts
    rules_match = re.search(r"^rules:\s*$", content, re.MULTILINE)
    if rules_match:
        yaml_section = content[len("--- yaml"):rules_match.start()].strip()
        remainder = content[rules_match.start():]
    else:
        # No rules section, parse entire frontmatter
        yaml_section = content[len("--- yaml"):].strip()
        remainder = ""

    try:
        parsed = yaml.safe_load(yaml_section)
        return parsed if parsed else {}, remainder
    except yaml.YAMLError as e:
        logger.warning(f"Failed to parse YAML frontmatter: {e}")
        return {}, content


def _parse_rules_from_content(content: str, frontmatter: Dict[str, Any]) -> List[Rule]:
    """Parse rule entries from the registry content.

    The registry uses a YAML-like list format for rules.
    """
    rules: List[Rule] = []

    # Find the rules: section start
    rules_match = re.search(r"^rules:\s*$", content, re.MULTILINE)
    if not rules_match:
        logger.warning("No 'rules:' section found in registry")
        return rules

    rules_content = content[rules_match.end():]

    # Find codex_mapping: to know where rules end
    codex_match = re.search(r"^codex_mapping:\s*$", rules_content, re.MULTILINE)
    if codex_match:
        rules_content = rules_content[:codex_match.start()]

    # Parse individual rule blocks using regex
    # Each rule starts with "- rule_id:"
    rule_pattern = re.compile(
        r"-\s*rule_id:\s*[\"']?([^\"'\n]+)[\"']?\s*\n"
        r"(?:\s+title:\s*[\"']?([^\"'\n]*)[\"']?\s*\n)?"
        r"(?:\s+scope:\s*[\"']?([^\"'\n]*)[\"']?\s*\n)?"
        r"(?:\s+enforcement:\s*[\"']?([^\"'\n]*)[\"']?\s*\n)?"
        r"(?:\s+diamond_hardness:\s*(\d+)\s*\n)?"
        r"(?:\s+tier:\s*[\"']?([^\"'\n]*)[\"']?\s*\n)?"
        r"(?:\s+family:\s*[\"']?([^\"'\n]*)[\"']?\s*\n)?",
        re.MULTILINE
    )

    for match in rule_pattern.finditer(rules_content):
        rule_id = match.group(1).strip()
        title = (match.group(2) or "").strip()
        scope = (match.group(3) or "").strip()
        enforcement = (match.group(4) or "").strip()
        diamond_hardness = int(match.group(5)) if match.group(5) else 100
        tier = (match.group(6) or "T0").strip()
        family = (match.group(7) or "").strip() or None

        rules.append(Rule(
            rule_id=rule_id,
            title=title,
            scope=scope,
            enforcement=enforcement,
            diamond_hardness=diamond_hardness,
            tier=tier,
            family=family,
        ))

    return rules


def _parse_families_from_frontmatter(frontmatter: Dict[str, Any]) -> Dict[str, RuleFamily]:
    """Parse rule families from the frontmatter."""
    families_data = frontmatter.get("families", {})
    families: Dict[str, RuleFamily] = {}

    for name, data in families_data.items():
        if not isinstance(data, dict):
            continue
        members = tuple(data.get("members", []))
        loading = data.get("loading", "on_demand")
        triggers = tuple(data.get("triggers", []))
        description = data.get("description", "")

        families[name] = RuleFamily(
            name=name,
            members=members,
            loading=loading,
            triggers=triggers,
            description=description,
        )

    return families


def load_rules_context(
    registry_path: Optional[Path] = None,
    triggers: Optional[List[str]] = None,
) -> RulesContext:
    """Load the rules context from the registry.

    This is the FRONT-GATE function that every engine process must call.
    It parses the rules_registry.md file and returns an immutable RulesContext.

    Args:
        registry_path: Path to rules_registry.md. Defaults to RULES_REGISTRY_PATH.
        triggers: Optional list of triggers to determine which families to load.
                  If None, loads "always" families plus all "on_demand" families.

    Returns:
        RulesContext with all loaded rules and governance objects.

    Raises:
        FileNotFoundError: If the registry file doesn't exist.
        ValueError: If the registry is malformed.
    """
    path = registry_path or RULES_REGISTRY_PATH

    if not path.is_file():
        raise FileNotFoundError(f"Rules registry not found: {path}")

    # Read and hash the file
    content = path.read_text(encoding="utf-8")
    digest = hashlib.sha256(content.encode("utf-8")).hexdigest()

    # Parse frontmatter and rules
    frontmatter, body = _parse_yaml_frontmatter(content)
    rules = _parse_rules_from_content(content, frontmatter)
    families = _parse_families_from_frontmatter(frontmatter)

    # Build rule lookup
    all_rules: Dict[str, Rule] = {r.rule_id: r for r in rules}

    # Categorize rules
    anomalon_axioms = tuple(r for r in rules if r.rule_id.startswith("ANOMALON"))
    prime_rules = tuple(r for r in rules if r.rule_id.startswith("PRIME"))
    governance_rules = tuple(r for r in rules if r.rule_id in ("004", "009"))

    # Determine which families to load
    loaded_family_names: set[str] = set()
    for name, family in families.items():
        if family.loading == "always":
            loaded_family_names.add(name)
        elif triggers:
            if any(t in family.triggers for t in triggers):
                loaded_family_names.add(name)
        else:
            # No triggers specified, load everything
            loaded_family_names.add(name)

    # Instantiate governance objects
    meta9 = Meta9Rules()
    meta10 = Meta10Axioms()

    logger.info(
        f"Loaded RulesContext: {len(rules)} rules, {len(families)} families, "
        f"{len(loaded_family_names)} loaded. Digest: {digest[:16]}..."
    )

    return RulesContext(
        anomalon_axioms=anomalon_axioms,
        prime_rules=prime_rules,
        governance_rules=governance_rules,
        active_rules=all_rules,
        families=families,
        loaded_families=frozenset(loaded_family_names),
        meta9=meta9,
        meta10=meta10,
        digest=digest,
        registry_path=path,
    )

"""Schema generator utilities for agent metrics.

This module provides utilities to:
- Render Jinja2 templates for agent metrics
- Generate self_evaluation.json files for agents
- Validate generated JSON against schemas

Usage:
    from sdlc.agents.schemas.generator import generate_self_evaluation

    # Generate for Blackrod (enforcer)
    json_str = generate_self_evaluation(
        agent_code='blackrod',
        agent_type='enforcer'
    )

    # Generate for a developer
    json_str = generate_self_evaluation(
        agent_code='developers',
        agent_type='developer',
        agent_level='senior'
    )

    # Generate for SME
    json_str = generate_self_evaluation(
        agent_code='database_sme',
        agent_type='sme',
        agent_specialty='postgres_indexing'
    )
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from jinja2 import Environment, FileSystemLoader, select_autoescape

# Schema directory paths
SCHEMAS_DIR = Path(__file__).parent
TEMPLATES_DIR = SCHEMAS_DIR / "templates"


def get_template_env() -> Environment:
    """Create Jinja2 environment for template rendering."""
    return Environment(
        loader=FileSystemLoader(str(TEMPLATES_DIR)),
        autoescape=select_autoescape(["html", "xml"]),
        trim_blocks=True,
        lstrip_blocks=True,
    )


def generate_self_evaluation(
    agent_code: str,
    agent_type: str,
    agent_level: str | None = None,
    agent_specialty: str | None = None,
    output_path: Path | str | None = None,
) -> str:
    """Generate self_evaluation.json for an agent.

    Args:
        agent_code: Unique agent identifier (e.g., 'blackrod')
        agent_type: Role type ('enforcer', 'developer', 'council', 'sme')
        agent_level: Seniority level (optional)
        agent_specialty: SME specialty (optional, required for sme type)
        output_path: Optional path to write the JSON file

    Returns:
        Generated JSON string
    """
    env = get_template_env()
    template = env.get_template("self_evaluation.json.j2")

    # Determine which role-specific sections to include
    include_flags = {
        "include_enforcer": agent_type == "enforcer",
        "include_developer": agent_type == "developer",
        "include_council": agent_type == "council",
        "include_sme": agent_type == "sme",
    }

    rendered = template.render(
        agent_code=agent_code,
        agent_type=agent_type,
        agent_level=agent_level,
        agent_specialty=agent_specialty,
        **include_flags,
    )

    # Validate JSON is well-formed
    try:
        parsed = json.loads(rendered)
        # Re-serialize with consistent formatting
        json_str = json.dumps(parsed, indent=2)
    except json.JSONDecodeError as e:
        raise ValueError(f"Generated invalid JSON: {e}") from e

    # Write to file if path provided
    if output_path:
        output_path = Path(output_path)
        output_path.parent.mkdir(parents=True, exist_ok=True)
        output_path.write_text(json_str)

    return json_str


def regenerate_agent_metrics(agent_dir: Path | str) -> str:
    """Regenerate self_evaluation.json for an agent from their agent.md.

    Reads the frontmatter from agent.md to determine agent_code and agent_type,
    then generates a fresh self_evaluation.json.

    Args:
        agent_dir: Path to agent directory containing agent.md

    Returns:
        Generated JSON string
    """
    import yaml

    agent_dir = Path(agent_dir)
    agent_md = agent_dir / "agent.md"

    if not agent_md.exists():
        raise FileNotFoundError(f"agent.md not found in {agent_dir}")

    # Parse frontmatter
    content = agent_md.read_text()
    if not content.startswith("---"):
        raise ValueError("agent.md must have YAML frontmatter")

    # Extract frontmatter between --- markers
    parts = content.split("---", 2)
    if len(parts) < 3:
        raise ValueError("Invalid frontmatter format in agent.md")

    frontmatter = yaml.safe_load(parts[1])

    agent_code = frontmatter.get("name", agent_dir.name)
    agent_type = _infer_agent_type(frontmatter)
    agent_level = frontmatter.get("level")

    # Generate and write
    output_path = agent_dir / "metrics" / "self_evaluation.json"
    return generate_self_evaluation(
        agent_code=agent_code,
        agent_type=agent_type,
        agent_level=agent_level,
        output_path=output_path,
    )


def _infer_agent_type(frontmatter: dict[str, Any]) -> str:
    """Infer agent type from frontmatter."""
    # Check explicit type
    if "agent_type" in frontmatter:
        return frontmatter["agent_type"]

    # Check level field for hints
    level = frontmatter.get("level", "").lower()
    if level == "enforcer":
        return "enforcer"

    # Check name for hints
    name = frontmatter.get("name", "").lower()
    if "sme" in name:
        return "sme"
    if "council" in name:
        return "council"

    # Check description
    desc = frontmatter.get("description", "").lower()
    if "enforc" in desc:
        return "enforcer"
    if "council" in desc or "governance" in desc:
        return "council"
    if "expert" in desc or "specialist" in desc:
        return "sme"

    # Default to developer
    return "developer"


def batch_regenerate(agents_root: Path | str) -> dict[str, str]:
    """Regenerate self_evaluation.json for all agents under a directory.

    Args:
        agents_root: Root directory containing agent subdirectories

    Returns:
        Dict mapping agent paths to generation status
    """
    agents_root = Path(agents_root)
    results = {}

    for agent_md in agents_root.rglob("agent.md"):
        agent_dir = agent_md.parent
        try:
            regenerate_agent_metrics(agent_dir)
            results[str(agent_dir)] = "success"
        except Exception as e:
            results[str(agent_dir)] = f"error: {e}"

    return results


if __name__ == "__main__":
    import sys

    if len(sys.argv) < 2:
        print("Usage: python -m sdlc.agents.schemas.generator <agent_dir>")
        print("       python -m sdlc.agents.schemas.generator --batch <agents_root>")
        sys.exit(1)

    if sys.argv[1] == "--batch":
        if len(sys.argv) < 3:
            print("Error: --batch requires agents_root path")
            sys.exit(1)
        results = batch_regenerate(sys.argv[2])
        for path, status in results.items():
            print(f"{path}: {status}")
    else:
        agent_dir = Path(sys.argv[1])
        try:
            regenerate_agent_metrics(agent_dir)
            print(f"Generated self_evaluation.json for {agent_dir}")
        except Exception as e:
            print(f"Error: {e}")
            sys.exit(1)

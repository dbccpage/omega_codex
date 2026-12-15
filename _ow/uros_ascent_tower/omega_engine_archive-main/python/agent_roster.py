"""
--- yaml
title: agent_roster
file_name: agent_roster.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/agent_roster.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Agent Roster Loader - Discovers and catalogs agents from database and filesystem.

Primary source: agents.agents database table
Secondary source: .anomalon/agents/ directory structure (numeric hierarchy)

Provides agent roster for sprint planners to use for task assignment.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Optional

from backend.logging_config import get_logger

log = get_logger(__name__)

# Base path for agent files (new location - numeric hierarchy)
DEFAULT_AGENTS_BASE = Path(".anomalon/agents")
# Anomalon agent hierarchy base
DEFAULT_ANOMALON_BASE = Path(".anomalon/agents/anomalon")


@dataclass
class AgentInfo:
    """Information about a single agent."""

    agent_code: str
    name: str
    model_tier: int
    specialty: str
    council: str
    path: str
    capabilities: list[str] = field(default_factory=list)
    reports_to: Optional[str] = None
    description: str = ""

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dict."""
        return {
            "agent_code": self.agent_code,
            "name": self.name,
            "model_tier": self.model_tier,
            "specialty": self.specialty,
            "council": self.council,
            "path": self.path,
            "capabilities": self.capabilities,
            "reports_to": self.reports_to,
            "description": self.description,
        }


@dataclass
class AgentRoster:
    """Complete roster of available agents organized by category."""

    sadc: dict[str, list[AgentInfo]] = field(default_factory=dict)
    university: dict[str, list[AgentInfo]] = field(default_factory=dict)
    upper_council: dict[str, list[AgentInfo]] = field(default_factory=dict)
    specialists: dict[str, list[AgentInfo]] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dict for passing to agents."""
        return {
            "sadc": {category: [a.to_dict() for a in agents] for category, agents in self.sadc.items()},
            "university": {dept: [a.to_dict() for a in agents] for dept, agents in self.university.items()},
            "upper_council": {council: [a.to_dict() for a in agents] for council, agents in self.upper_council.items()},
            "specialists": {category: [a.to_dict() for a in agents] for category, agents in self.specialists.items()},
            "summary": self.get_summary(),
        }

    def get_summary(self) -> dict[str, Any]:
        """Get a summary of available agents."""
        return {
            "total_agents": self.count_total(),
            "sadc_agents": sum(len(agents) for agents in self.sadc.values()),
            "university_agents": sum(len(agents) for agents in self.university.values()),
            "upper_council_agents": sum(len(agents) for agents in self.upper_council.values()),
            "specialist_agents": sum(len(agents) for agents in self.specialists.values()),
            "by_tier": self._count_by_tier(),
        }

    def count_total(self) -> int:
        """Count total agents."""
        total = 0
        for category in [self.sadc, self.university, self.upper_council, self.specialists]:
            total += sum(len(agents) for agents in category.values())
        return total

    def _count_by_tier(self) -> dict[int, int]:
        """Count agents by model tier."""
        counts: dict[int, int] = {}
        for category in [self.sadc, self.university, self.upper_council, self.specialists]:
            for agents in category.values():
                for agent in agents:
                    counts[agent.model_tier] = counts.get(agent.model_tier, 0) + 1
        return counts

    def get_agents_for_specialty(self, specialty: str) -> list[AgentInfo]:
        """Find agents matching a specialty."""
        results = []
        for category in [self.sadc, self.university, self.upper_council, self.specialists]:
            for agents in category.values():
                for agent in agents:
                    if specialty.lower() in agent.specialty.lower():
                        results.append(agent)
        return results

    def get_agents_by_tier(self, max_tier: int) -> list[AgentInfo]:
        """Get agents at or below a model tier (lower tier = more capable)."""
        results = []
        for category in [self.sadc, self.university, self.upper_council, self.specialists]:
            for agents in category.values():
                for agent in agents:
                    if agent.model_tier <= max_tier:
                        results.append(agent)
        return results


class AgentRosterLoader:
    """
    Loads agent roster from database or filesystem.

    Primary source: agents.agents database table (preferred)
    Secondary source: .anomalon/agents/ directory structure (fallback)
    """

    def __init__(self, anomalon_base: Optional[Path] = None, use_database: bool = True):
        self.anomalon_base = anomalon_base or DEFAULT_ANOMALON_BASE
        self.agents_base = DEFAULT_AGENTS_BASE
        self.use_database = use_database

    def load_from_database(self) -> AgentRoster:
        """Load agent roster from database (preferred method)."""
        try:
            from sqlalchemy import text

            from backend.agents.db import get_agents_engine

            engine = get_agents_engine()
            roster = AgentRoster()

            with engine.connect() as conn:
                # Query all agents with their skills
                result = conn.execute(
                    text("""
                    SELECT
                        a.agent_id::text,
                        a.agent_name,
                        a.agent_slug,
                        a.level_code,
                        a.council_code,
                        a.department_code,
                        COALESCE(
                            (SELECT string_agg(s.skill_id, ',')
                             FROM agents.skills s
                             WHERE s.agent_id = a.agent_id),
                            ''
                        ) as skills
                    FROM agents.agents a
                    ORDER BY a.agent_slug
                """)
                )

                for row in result:
                    agent_slug = row[2]
                    skills = row[6].split(",") if row[6] else []

                    agent = AgentInfo(
                        agent_code=agent_slug,
                        name=row[1],
                        model_tier=self._infer_model_tier(agent_slug),
                        specialty=self._infer_specialty(agent_slug),
                        council=self._infer_council(agent_slug),
                        path=f".anomalon/agents/anomalon/{agent_slug}/agent.md",
                        capabilities=skills,
                        description=row[1],
                    )

                    # Categorize agent
                    self._categorize_agent(roster, agent)

            log.info(
                "Agent roster loaded from database",
                total_agents=roster.count_total(),
            )
            return roster

        except Exception as e:
            log.warning(f"Failed to load from database, falling back to filesystem: {e}")
            return self.load_full_roster()

    def _infer_model_tier(self, agent_slug: str) -> int:
        """Infer model tier from agent slug."""
        slug = agent_slug.lower()
        if any(x in slug for x in ["architect", "vp_", "svp_", "president"]):
            return 1
        if any(x in slug for x in ["senior", "lead", "team_leader", "professor"]):
            return 2
        if any(x in slug for x in ["advanced", "associate"]):
            return 3
        if any(x in slug for x in ["junior", "novice", "undergraduate"]):
            return 5
        return 3  # Default

    def _infer_specialty(self, agent_slug: str) -> str:
        """Infer specialty from agent slug."""
        slug = agent_slug.lower()
        if "backend" in slug:
            return "backend"
        if "frontend" in slug:
            return "frontend"
        if "fullstack" in slug or "full_stack" in slug:
            return "fullstack"
        if "postgres" in slug or "sqlserver" in slug:
            return "database"
        if "devops" in slug or "noc" in slug:
            return "devops"
        if "test" in slug or "qa" in slug:
            return "testing"
        if "security" in slug:
            return "security"
        if "professor" in slug or "student" in slug:
            return "research"
        return "general"

    def _infer_council(self, agent_slug: str) -> str:
        """Infer council from agent slug."""
        slug = agent_slug.lower()
        if any(x in slug for x in ["developer", "backend", "frontend", "devops", "noc"]):
            return "sadc"
        if any(x in slug for x in ["professor", "student", "undergraduate"]):
            return "university"
        return "general"

    def _categorize_agent(self, roster: AgentRoster, agent: AgentInfo) -> None:
        """Add agent to appropriate roster category."""
        slug = agent.agent_code.lower()

        # SADC categories
        if any(x in slug for x in ["developer", "backend", "frontend", "fullstack"]):
            roster.sadc.setdefault("developers", []).append(agent)
        elif "test" in slug or "qa" in slug:
            roster.sadc.setdefault("testers", []).append(agent)
        elif "review" in slug:
            roster.sadc.setdefault("reviewers", []).append(agent)
        elif "architect" in slug:
            roster.sadc.setdefault("architects", []).append(agent)
        elif any(x in slug for x in ["scrum", "sprint", "product"]):
            roster.sadc.setdefault("product", []).append(agent)
        elif any(x in slug for x in ["lead", "team_leader"]):
            roster.sadc.setdefault("leads", []).append(agent)
        # University categories
        elif "professor" in slug or "student" in slug or "undergraduate" in slug:
            specialty = self._extract_subject(slug)
            roster.university.setdefault(specialty, []).append(agent)
        # Specialists
        elif "security" in slug:
            roster.specialists.setdefault("security", []).append(agent)
        elif "devops" in slug or "noc" in slug:
            roster.specialists.setdefault("devops", []).append(agent)
        else:
            roster.specialists.setdefault("other", []).append(agent)

    def _extract_subject(self, slug: str) -> str:
        """Extract academic subject from slug."""
        # Remove common prefixes/suffixes
        for prefix in [
            "professor_of_",
            "assistant_professor_of_",
            "associate_professor_of_",
            "undergraduate_of_",
            "undergraduate_student_of_",
        ]:
            if slug.startswith(prefix):
                return slug[len(prefix) :].split("_")[0]
        return "general"

    def load_full_roster(self) -> AgentRoster:
        """Load the complete agent roster."""
        roster = AgentRoster()

        # Load SADC agents
        sadc_path = (
            self.anomalon_base / "curious_council" / "logos_council" / "software_architecture_development_council"
        )
        if sadc_path.exists():
            roster.sadc = self._load_sadc_agents(sadc_path)

        # Load University agents
        university_path = (
            self.anomalon_base
            / "curious_council"
            / "upper_council"
            / "research_council"
            / "logos_university"
            / "departments"
        )
        if university_path.exists():
            roster.university = self._load_university_agents(university_path)

        # Load Upper Council agents
        upper_council_path = self.anomalon_base / "curious_council" / "upper_council"
        if upper_council_path.exists():
            roster.upper_council = self._load_upper_council_agents(upper_council_path)

        # Load specialists (cognitive warfare, security, etc.)
        roster.specialists = self._load_specialists()

        log.info(
            "Agent roster loaded",
            total_agents=roster.count_total(),
            sadc=sum(len(a) for a in roster.sadc.values()),
            university=sum(len(a) for a in roster.university.values()),
        )

        return roster

    def _load_sadc_agents(self, sadc_path: Path) -> dict[str, list[AgentInfo]]:
        """Load SADC (Software Development Council) agents."""
        agents: dict[str, list[AgentInfo]] = {
            "developers": [],
            "testers": [],
            "reviewers": [],
            "architects": [],
            "leads": [],
            "product": [],
        }

        # Scan dev directory
        dev_path = sadc_path / "dev"
        if dev_path.exists():
            for specialty_dir in dev_path.iterdir():
                if specialty_dir.is_dir():
                    specialty = specialty_dir.name
                    for agent_file in specialty_dir.rglob("*.md"):
                        agent = self._parse_agent_file(agent_file, "sadc", specialty)
                        if agent:
                            agents["developers"].append(agent)

        # Scan qa directory
        qa_path = sadc_path / "qa"
        if qa_path.exists():
            for agent_file in qa_path.rglob("*.md"):
                agent = self._parse_agent_file(agent_file, "sadc", "qa")
                if agent:
                    if "reviewer" in agent.agent_code.lower():
                        agents["reviewers"].append(agent)
                    else:
                        agents["testers"].append(agent)

        # Load individual SADC agents
        for agent_dir in ["product_owner", "sprint_architect", "scrum_master"]:
            agent_path = sadc_path / agent_dir
            if agent_path.exists():
                for agent_file in agent_path.glob("*.md"):
                    agent = self._parse_agent_file(agent_file, "sadc", agent_dir)
                    if agent:
                        if "architect" in agent_dir:
                            agents["architects"].append(agent)
                        elif "product" in agent_dir:
                            agents["product"].append(agent)
                        else:
                            agents["leads"].append(agent)

        return agents

    def _load_university_agents(self, departments_path: Path) -> dict[str, list[AgentInfo]]:
        """Load Logos University agents."""
        agents: dict[str, list[AgentInfo]] = {}

        for dept_dir in departments_path.iterdir():
            if dept_dir.is_dir() and dept_dir.name.startswith(("0", "1", "2")):
                # Extract department name (e.g., "001_mathematics" -> "mathematics")
                dept_name = "_".join(dept_dir.name.split("_")[1:])
                agents[dept_name] = []

                # Scan all subdirectories for agent files
                for agent_file in dept_dir.rglob("*.md"):
                    agent = self._parse_agent_file(agent_file, "university", dept_name)
                    if agent:
                        agents[dept_name].append(agent)

        return agents

    def _load_upper_council_agents(self, upper_council_path: Path) -> dict[str, list[AgentInfo]]:
        """Load Upper Council agents (excluding university, handled separately)."""
        agents: dict[str, list[AgentInfo]] = {}

        for council_dir in upper_council_path.iterdir():
            if council_dir.is_dir() and council_dir.name != "research_council":
                council_name = council_dir.name.replace("_council", "")
                agents[council_name] = []

                for agent_file in council_dir.rglob("*.md"):
                    # Skip university agents (handled separately)
                    if "logos_university" in str(agent_file):
                        continue

                    agent = self._parse_agent_file(agent_file, "upper_council", council_name)
                    if agent:
                        agents[council_name].append(agent)

        return agents

    def _load_specialists(self) -> dict[str, list[AgentInfo]]:
        """Load specialist agents from various locations."""
        agents: dict[str, list[AgentInfo]] = {
            "security": [],
            "cognitive_warfare": [],
            "devops": [],
            "data_operations": [],
        }

        # Cognitive Warfare Command
        cogwar_path = (
            self.anomalon_base
            / "curious_council"
            / "upper_council"
            / "war_and_defense_council"
            / "2_cognitive_warfare_command"
        )
        if cogwar_path.exists():
            for agent_file in cogwar_path.rglob("*.md"):
                agent = self._parse_agent_file(agent_file, "specialists", "cognitive_warfare")
                if agent:
                    agents["cognitive_warfare"].append(agent)

        # Data Operations Council
        data_ops_path = self.anomalon_base / "curious_council" / "upper_council" / "data_operations_council"
        if data_ops_path.exists():
            for agent_file in data_ops_path.rglob("*.md"):
                agent = self._parse_agent_file(agent_file, "specialists", "data_operations")
                if agent:
                    agents["data_operations"].append(agent)

        return agents

    def _parse_agent_file(self, file_path: Path, council: str, specialty: str) -> Optional[AgentInfo]:
        """Parse an agent markdown file to extract info."""
        try:
            content = file_path.read_text(encoding="utf-8")

            # Extract agent code
            agent_code_match = re.search(r"\*\*Agent Code\*\*:?\s*`?([^`\n]+)`?", content)
            agent_code = agent_code_match.group(1).strip() if agent_code_match else file_path.stem

            # Extract name from title or filename
            name_match = re.search(r"^#\s+(.+)$", content, re.MULTILINE)
            name = name_match.group(1).strip() if name_match else agent_code.replace("_", " ").title()

            # Extract model tier
            tier_match = re.search(r"\*\*Model Tier\*\*:?\s*(\d+)", content)
            model_tier = int(tier_match.group(1)) if tier_match else 3

            # Extract reports to
            reports_match = re.search(r"\*\*Reports To\*\*:?\s*(.+)", content)
            reports_to = reports_match.group(1).strip() if reports_match else None

            # Extract description from first paragraph after header
            desc_match = re.search(r"^#[^\n]+\n+([^\n#]+)", content, re.MULTILINE)
            description = desc_match.group(1).strip()[:200] if desc_match else ""

            return AgentInfo(
                agent_code=agent_code,
                name=name,
                model_tier=model_tier,
                specialty=specialty,
                council=council,
                path=str(file_path.relative_to(self.anomalon_base)),
                reports_to=reports_to,
                description=description,
            )

        except Exception as e:
            log.warning(f"Failed to parse agent file {file_path}: {e}")
            return None

    def get_roster_for_task_assignment(self) -> dict[str, Any]:
        """
        Get a simplified roster optimized for task assignment prompts.

        Returns a structure that helps agents understand what resources
        are available for assignment.
        """
        roster = self.load_full_roster()

        # Create assignment-focused view
        return {
            "available_resources": {
                "developers": {
                    "senior": [a.to_dict() for a in roster.sadc.get("developers", []) if a.model_tier <= 2],
                    "mid_level": [a.to_dict() for a in roster.sadc.get("developers", []) if 2 < a.model_tier <= 4],
                    "junior": [a.to_dict() for a in roster.sadc.get("developers", []) if a.model_tier > 4],
                },
                "architects": [a.to_dict() for a in roster.sadc.get("architects", [])],
                "testers": [a.to_dict() for a in roster.sadc.get("testers", [])],
                "reviewers": [a.to_dict() for a in roster.sadc.get("reviewers", [])],
                "product_owners": [a.to_dict() for a in roster.sadc.get("product", [])],
            },
            "specialists_by_domain": {
                "mathematics": [a.to_dict() for a in roster.university.get("mathematics", [])],
                "physics": [a.to_dict() for a in roster.university.get("physics", [])],
                "cognitive_science": [a.to_dict() for a in roster.university.get("cognitive_science", [])],
                "network_science": [a.to_dict() for a in roster.university.get("network_science", [])],
                "security": [a.to_dict() for a in roster.specialists.get("security", [])],
                "cognitive_warfare": [a.to_dict() for a in roster.specialists.get("cognitive_warfare", [])],
                "data_operations": [a.to_dict() for a in roster.specialists.get("data_operations", [])],
            },
            "model_tier_guide": {
                0: "Opus - Complex reasoning, architecture, critical decisions",
                1: "Opus - Senior specialist work",
                2: "Sonnet - Standard development, most tasks",
                3: "Sonnet - Routine development",
                4: "Sonnet - Simple implementation",
                5: "Haiku - Simple tasks, boilerplate, formatting",
            },
            "assignment_guidelines": [
                "Match task complexity to model tier (lower tier = harder tasks)",
                "Use university specialists for domain-specific problems",
                "Assign reviewers from same or higher tier than implementer",
                "Cognitive warfare specialists for manipulation detection",
                "Data operations for ETL, scraping, database work",
            ],
            "summary": roster.get_summary(),
        }

    def save_roster_json(self, output_path: Path) -> None:
        """Save the full roster to a JSON file."""
        roster = self.load_full_roster()
        output_path.parent.mkdir(parents=True, exist_ok=True)

        with open(output_path, "w") as f:
            json.dump(roster.to_dict(), f, indent=2)

        log.info(f"Roster saved to {output_path}")

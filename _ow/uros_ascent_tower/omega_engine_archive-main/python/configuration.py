"""
--- yaml
title: configuration
file_name: configuration.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/configuration.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


"""
LEVEL 2: PERSONA CONFIGURATION (The Identity).

Defines the immutable constraints of the Agent Functor.
Parses legacy .md files from .anomalon/.agents into strongly-typed configs.
"""

from typing import Optional, List, Dict, Any
from dataclasses import dataclass, field
from pathlib import Path
import re
import yaml

@dataclass
class AgentConfig:
    """
    The Immutable Persona Configuration.
    Defines the 'Self' of the Agent Monad.
    """
    id: str  # e.g. "monkey", "sentinel"
    name: str # e.g. "The Monkey", "The Sentinel"
    role: str # e.g. "High Entropy Generator", "Low Entropy Compressor"
    system_prompt: str
    temperature: float = 0.5
    constraints: List[str] = field(default_factory=list)
    skill_allowlist: List[str] = field(default_factory=list) # Latched skills (Autoskill)
    
    @classmethod
    def from_markdown(cls, path: Path) -> "AgentConfig":
        """
        Parse a legacy agent definition file (.md) into a strong configuration.
        Expected format: YAML frontmatter + Markdown body (System Prompt).
        """
        if not path.exists():
            raise FileNotFoundError(f"Agent config file not found: {path}")
            
        content = path.read_text(encoding="utf-8")
        
        # 1. Extract Frontmatter
        frontmatter_match = re.search(r"^---\n(.*?)\n---", content, re.DOTALL)
        metadata = {}
        system_prompt = content
        
        if frontmatter_match:
            frontmatter_str = frontmatter_match.group(1)
            try:
                metadata = yaml.safe_load(frontmatter_str) or {}
                # Remove frontmatter from system prompt
                system_prompt = content[frontmatter_match.end():].strip()
            except yaml.YAMLError as e:
                # Log warning, proceed with defaults
                pass
                
        # 2. Extract Fields or Defaults
        agent_id = metadata.get("name", path.stem).lower()
        name = metadata.get("title", agent_id.title())
        role = metadata.get("description", "Agent")
        
        # Heuristic for temperature based on role/name keywords
        temp = 0.5
        if "monkey" in agent_id or "jester" in agent_id or "stochastic" in role.lower():
            temp = 0.8
        elif "sentinel" in agent_id or "auditor" in agent_id or "deterministic" in role.lower():
            temp = 0.0
            
        return cls(
            id=agent_id,
            name=name,
            role=role,
            system_prompt=system_prompt,
            temperature=temp,
            constraints=metadata.get("constraints", []),
            skill_allowlist=metadata.get("skills", [])
        )

def load_agent_config(agent_id: str, repo_root: Path) -> AgentConfig:
    """
    Load an agent configuration by ID from the .agents/ directory.
    """
    # Try different locations: .agents, .claude/agents, anomalon_kernel/.agents
    candidates = [
        repo_root / "anomalon_kernel" / ".agents" / f"{agent_id}.md",
        repo_root / ".claude" / "agents" / f"{agent_id}.md",
        repo_root / ".anomalon" / "agents" / f"{agent_id}.md"
    ]
    
    for path in candidates:
        if path.exists():
            return AgentConfig.from_markdown(path)
            
    raise FileNotFoundError(f"Agent config for '{agent_id}' not found in candidate paths.")

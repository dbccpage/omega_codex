"""
--- yaml
title: init_agents
file_name: init_agents.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/init_agents.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Initialize SDLC Agents

Seeds the sdlc.agents table with default agent definitions.
Run after creating the SDLC schema.
"""

from anomalon_kernel.infrastructure.database import get_sdlc_session
from backend.logging_config import get_logger
from anomalon_kernel.application.services.sdlc.service import SDLCService

log = get_logger(__name__)

# Default agent definitions (slug and name only - other metadata in agent.md files)
DEFAULT_AGENTS = [
    {"agent_slug": "developer", "agent_name": "Developer Agent"},
    {"agent_slug": "tester", "agent_name": "Tester Agent"},
    {"agent_slug": "reviewer", "agent_name": "Reviewer Agent"},
    {"agent_slug": "security", "agent_name": "Security Agent"},
    {"agent_slug": "scrum_master", "agent_name": "Scrum Master Agent"},
    {"agent_slug": "sprint_architect", "agent_name": "Sprint Architect Agent"},
    {"agent_slug": "product_owner", "agent_name": "Product Owner Agent"},
    {"agent_slug": "devops", "agent_name": "DevOps Agent"},
    {"agent_slug": "blackrod", "agent_name": "Blackrod Agent"},
]


def init_agents():
    """Initialize default agents in the SDLC schema."""
    db = next(get_sdlc_session())
    try:
        service = SDLCService(db)

        for agent_def in DEFAULT_AGENTS:
            agent = service.get_or_create_agent(
                agent_slug=agent_def["agent_slug"],
                agent_name=agent_def["agent_name"],
            )
            log.info(
                "Agent initialized",
                agent_slug=agent.agent_slug,
                agent_name=agent.agent_name,
            )

        log.info("SDLC agents initialized", count=len(DEFAULT_AGENTS))

    finally:
        db.close()


if __name__ == "__main__":
    init_agents()
    print(f"Initialized {len(DEFAULT_AGENTS)} agents")

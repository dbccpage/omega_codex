"""
--- yaml
title: sovereign_orchestrator
file_name: sovereign_orchestrator.py
file_location: ~/anomalon_kernel/.security/.scenarios
status: Crystallized
invariance_level: Tier 5
logic_system: Woland Meta-Director
substrate: Python / Orchestration
---
"""

from pathlib import Path

import structlog

from anomalon_kernel.domain import Result

try:
    from anomalon_kernel.infrastructure.security.sovereign_scheduler import SovereignScheduler
except ImportError:

    class SovereignScheduler:
        """
        Fallback SovereignScheduler used when the canonical implementation
        in `anomalon_kernel.security.sovereign_scheduler` is unavailable.

        This stub is intentionally minimal and will raise NotImplementedError
        when used, making it explicit that a real scheduler implementation
        is required for runtime use.
        """

        def dispatch_agent(self, agent_name: str, payload: dict) -> Result:
            """
            Dispatch an agent by name with the given payload.

            This fallback implementation is not intended for production use.
            """
            raise NotImplementedError(
                "SovereignScheduler is not available. "
                "Ensure `anomalon_kernel.security.sovereign_scheduler` is present "
                "and provides a SovereignScheduler implementation."
            )


from anomalon_kernel.infrastructure.security.margarita_context_flyover import MargaritaFlyover
from anomalon_kernel.infrastructure.security.master_assembler import MasterAssembler

try:
    from anomalon_kernel.infrastructure.security.yeshua_truth_verification import YeshuaWitness
except ImportError:

    class YeshuaWitness:
        """Fallback stub — yeshua_truth_verification not yet implemented."""

        def judge_soul(self, context):
            raise NotImplementedError("YeshuaWitness is not available.")

logger = structlog.get_logger()


class SovereignOrchestrator:
    """
    T5: Woland. Directs the performance and manages the retinue.
    """

    def __init__(self):
        self.scheduler = SovereignScheduler()
        self.margarita = MargaritaFlyover(Path("~/anomalon/kernel").expanduser())
        self.yeshua = YeshuaWitness(logger)
        self.master = MasterAssembler(logger)

    def enact_performance(self, query: str):
        """
        Executes the full Diamond Press ritual.
        """
        logger.info("performance_started", director="Woland")

        # 1. THE GATE (Hella / T1)
        self.scheduler.dispatch_agent("hella", {"input": query})

        # 2. THE SOUP (Monkey / T2)
        # If difficult, we trigger the subsidiary retinue path.
        soup = self.scheduler.dispatch_agent("monkey", {"query": query}).unwrap()

        # 3. THE PRUNING (Jester / T4)
        stabilized = self.scheduler.dispatch_agent("jester", {"draft": soup}).unwrap()

        # 4. THE MAP (Margarita / T6)
        context = self.margarita.execute_flyover(stabilized).unwrap()

        # 5. THE VERDICT (Yeshua / T7)
        blessing = self.yeshua.judge_soul(context).unwrap()

        # 6. THE MANUSCRIPT (Master / T0)
        manuscript = self.master.assemble_manuscript(blessing, context).unwrap()

        logger.info("performance_concluded", result="manuscripts_dont_burn")
        return manuscript

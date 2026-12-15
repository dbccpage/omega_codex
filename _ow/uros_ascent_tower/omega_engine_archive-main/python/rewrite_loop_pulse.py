"""
--- yaml
title: rewrite_loop_pulse
file_name: rewrite_loop_pulse.py
file_location: ~/anomalon/anomalon_kernel/scripts/rewrite_loop_pulse.py
status: Goo
invariance_level: Tier 3
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Rewrite Loop Pulse: One pulse of the classification-preserving self-modification loop.

Note: This script was formerly named "autopoietic_loop_pulse.py" but was renamed
to avoid LLM confusion with fantasy/oracle associations. The system implements
classification-preserving self-modification (rewrite rules), not true autopoiesis.
"""
import asyncio
import logging
import sys
from pathlib import Path

from anomalon_kernel.application.services.retinue.character_invoker import CharacterInvoker
from anomalon_kernel.application.services.retinue.orchestrator import RetinueOrchestrator
from anomalon_kernel.application.services.retinue.scenarios import FULL_CAST
from anomalon_kernel.application.services.retinue.types import AuditTarget
from anomalon_kernel.application.services.lambda_curator import LambdaCurator

logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
logger = logging.getLogger("rewrite_loop")

async def run_loop(target_file: str):
    logger.info("==========================================")
    logger.info("O M E G A   I M P U L S E   P U L S E")
    logger.info(f"Targeting: {target_file}")
    logger.info("==========================================")
    
    path = Path(target_file)
    if not path.exists():
        logger.error(f"Target file not found: {target_file}")
        return
        
    content = path.read_text(encoding="utf-8")
    
    target = AuditTarget(
        file_path=str(path),
        content=content,
        selection_reason="omega_impulse"
    )
    
    from anomalon_kernel.application.services.retinue.model_router import ModelRouter

    # 1. Initialize Retinue (ModelRouter inside CharacterInvoker handles LLM calls)
    router = ModelRouter()
    invoker = CharacterInvoker(router)
    
    # Run a minimal cast for speed if needed, or FULL_CAST for full rewrite loop
    # Utilizing Woland's Retinue
    orchestrator = RetinueOrchestrator(invoker, cast=FULL_CAST)
    
    # 2. Run Audit -> Synthesize Lambdas -> Curator evaluates & registers survivors
    # Synthesize lambdas is automatically called at the end of the orchestrator run
    logger.info("Invoking Retinue...")
    result = await orchestrator._run_audit_async([target])
    
    if result.is_ok:
        session = result.unwrap()
        logger.info(f"Retinue Session Complete: {session.session_id}")
        logger.info(f"Total Cost: ${session.total_cost_usd:.4f}")
        logger.info(f"Output Directory: {session.session_dir}")
        
        # 3. Verify Lambda Registry State Post-Synthesis
        curator = LambdaCurator()
        registry_count = len(curator._existing_registry)
        logger.info(f"Kernel Registry now holds {registry_count} canonical lambdas.")
        logger.info("Autopoietic loop completed successfully.")
    else:
        logger.error(f"Retinue Session failed: {result.unwrap_err()}")
        
if __name__ == "__main__":
    target = sys.argv[1] if len(sys.argv) > 1 else "anomalon_kernel/docs/reference/architecture/rust_refactor_plan.md"
    asyncio.run(run_loop(target))

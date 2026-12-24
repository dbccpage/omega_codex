"""
--- yaml
title: sentinel_poller
file_name: sentinel_poller.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Sentinel Polling Job.
Periodically runs sentinel checks to detect anomalies and raise alerts.

Run with: python -m anomalon_kernel.agents.sentinel_poller
"""

import asyncio
import logging

from .sentinel_triggers import check_auto_escalation, check_calibration_poor, check_orphaned_blobs

# Configure logging
logging.basicConfig(level=logging.INFO, format="%(asctime)s - %(name)s - %(levelname)s - %(message)s")
logger = logging.getLogger("sentinel_poller")

POLL_INTERVAL_SECONDS = 300  # 5 minutes


def run_checks():
    """Run all sentinel checks."""
    try:
        logger.info("Starting sentinel checks...")

        # 1. Check for orphaned BLOBs
        orphans = check_orphaned_blobs()
        if orphans:
            logger.warning(f"Raised {len(orphans)} AGENT_ORPHAN alerts")

        # 2. Check for poor calibration
        poor_calib = check_calibration_poor()
        if poor_calib:
            logger.warning(f"Raised {len(poor_calib)} CALIBRATION_POOR alerts")

        # 3. Check Auto-Escalation
        enforcements = check_auto_escalation()
        if enforcements:
            logger.critical(f"Triggered {len(enforcements)} Blackrod Enforcements")

        logger.info("Sentinel checks complete.")

    except Exception as e:
        logger.exception(f"Error executing sentinel checks: {e}")


async def run_poller_loop():
    """Main polling loop."""
    logger.info(f"Sentinel Poller started (Interval: {POLL_INTERVAL_SECONDS}s)")

    while True:
        run_checks()
        await asyncio.sleep(POLL_INTERVAL_SECONDS)


if __name__ == "__main__":
    try:
        asyncio.run(run_poller_loop())
    except KeyboardInterrupt:
        logger.info("Sentinel Poller stopped by user.")

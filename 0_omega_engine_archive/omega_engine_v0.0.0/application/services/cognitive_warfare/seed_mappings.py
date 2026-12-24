"""
--- yaml
title: seed_mappings
file_name: seed_mappings.py
file_location: ~/anomalon/anomalon_kernel/application/services/cognitive_warfare/seed_mappings.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Seed script for signal-to-component score mappings.

Populates the signal_component_mappings table with the designed
relationships between detection signals and claim bullshit
score component dimensions.

Usage:
    python -m backend.cognitive_warfare.seed_mappings
"""

import logging
from typing import Any

from sqlalchemy import text

from anomalon_kernel.application.services.cognitive_warfare.models import Base, SignalComponentMapping
from anomalon_kernel.infrastructure.connections.db_connections import get_database_registry

logger = logging.getLogger(__name__)

# Signal to component dimension mappings
# Based on Sprint 056 design document
import yaml
from pathlib import Path

def load_signal_component_mappings() -> list[dict[str, Any]]:
    """Load signal mappings from YAML file."""
    yaml_path = Path(__file__).parent / "signal_mappings.yaml"
    with open(yaml_path, "r", encoding="utf-8") as f:
        return yaml.safe_load(f)

# Signal to component dimension mappings
# Based on Sprint 056 design document
# Loaded from signal_mappings.yaml
SIGNAL_COMPONENT_MAPPINGS = load_signal_component_mappings()


def create_schema_if_not_exists(session) -> None:
    """Ensure cognitive_exploits schema exists."""
    session.execute(text("CREATE SCHEMA IF NOT EXISTS cognitive_exploits"))
    session.commit()


def create_tables_if_not_exist(session) -> None:
    """Create tables if they don't exist."""
    # Get the engine from the session
    engine = session.get_bind()
    Base.metadata.create_all(engine)


def seed_signal_component_mappings(dry_run: bool = False) -> int:
    """
    Seed the signal_component_mappings table.

    Args:
        dry_run: If True, only report what would be done

    Returns:
        Number of mappings inserted
    """
    registry = get_database_registry()

    with registry.get_session("cognitive_warfare") as session:
        # Always ensure schema and tables exist (even for dry-run, to check existing)
        create_schema_if_not_exists(session)
        create_tables_if_not_exist(session)

        inserted_count = 0
        pending_inserts: list[tuple[str, str]] = []  # Track for post-commit logging

        for mapping_data in SIGNAL_COMPONENT_MAPPINGS:
            # Check if mapping already exists
            existing = (
                session.query(SignalComponentMapping)
                .filter_by(
                    signal_code=mapping_data["signal_code"],
                    component_dimension=mapping_data["component_dimension"],
                )
                .first()
            )

            signal = mapping_data["signal_code"]
            dimension = mapping_data["component_dimension"]

            if existing:
                logger.debug("Mapping exists: %s -> %s", signal, dimension)
                continue

            if dry_run:
                logger.info("Would insert: %s -> %s", signal, dimension)
            else:
                mapping = SignalComponentMapping(**mapping_data)
                session.add(mapping)
                pending_inserts.append((signal, dimension))

            inserted_count += 1

        if not dry_run:
            try:
                session.commit()
                # Log AFTER commit succeeds (calibration integrity)
                for signal, dimension in pending_inserts:
                    logger.info("Inserted: %s -> %s", signal, dimension)
            except Exception:
                session.rollback()
                logger.error("Commit failed, rolled back %d mappings", len(pending_inserts))
                raise

        return inserted_count


def main() -> None:
    """Run seed script."""
    import argparse

    parser = argparse.ArgumentParser(description="Seed signal-to-component mappings")
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Only report what would be done",
    )
    args = parser.parse_args()

    logging.basicConfig(
        level=logging.INFO,
        format="%(asctime)s - %(name)s - %(levelname)s - %(message)s",
    )

    count = seed_signal_component_mappings(dry_run=args.dry_run)
    action = "Would insert" if args.dry_run else "Inserted"
    print(f"{action} {count} signal-to-component mappings")


if __name__ == "__main__":
    main()

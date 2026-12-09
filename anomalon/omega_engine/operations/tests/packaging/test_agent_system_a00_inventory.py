# -*- coding: utf-8 -*-
"""Tests for agent_system_a00_inventory forwarder use case.

Clean Architecture Layer: Operations Tests (anomalon/omega_engine/operations/tests/packaging/)
AuthorityEffect: None.
"""

from __future__ import annotations

import sys
from unittest.mock import patch

from anomalon.omega_engine.operations.use_cases.packaging import agent_system_a00_inventory
from anomalon.omega_engine.operations.use_cases.packaging.inventory import main as inventory_main


def test_agent_system_a00_inventory_forwards_main() -> None:
    """agent_system_a00_inventory exposes inventory.main callable."""
    assert agent_system_a00_inventory.main is inventory_main


def test_agent_system_a00_inventory_help_invoked() -> None:
    """Forwarded main responds to --help argument cleanly."""
    with patch.object(sys, "argv", ["agent_system_a00_inventory.py", "--help"]):
        try:
            inventory_main(["--help"])
        except SystemExit as exc:
            assert exc.code == 0

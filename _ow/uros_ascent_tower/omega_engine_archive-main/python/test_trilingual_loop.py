#!/usr/bin/env python3
"""Unit tests for PFP Tri-Lingual Loop Engine and GTLA Swarm Self-Review Protocol."""

import sys
from pathlib import Path

# Bootstrap REPO_ROOT into sys.path
REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(REPO_ROOT / "omega_engine_py") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "omega_engine_py"))

import unittest
from omega_engine_py.omega_symbol_game.trilingual_loop import PFPTrilingualEngine


class TestPFPTrilingualEngine(unittest.TestCase):
    def setUp(self):
        self.engine = PFPTrilingualEngine(repo_root=REPO_ROOT)

    def test_run_python_fragment_pass(self):
        code = "def check(): return 42\nres = check()"
        status, msg = self.engine.run_python_fragment(code)
        self.assertEqual(status, "PASS")
        self.assertIn("Executed cleanly", msg)

    def test_run_python_fragment_fail(self):
        code = "raise ValueError('Test Failure')"
        status, msg = self.engine.run_python_fragment(code)
        self.assertEqual(status, "FAIL")
        self.assertIn("ValueError", msg)

    def test_process_pfp_packet(self):
        packet = {
            "pfp_packet": {
                "packet_id": "PFP-TEST-001",
                "sender_agent": "unit-tester",
                "code_fragment": {"language": "python", "content": "x = 100"},
            }
        }
        receipt = self.engine.process_pfp_packet(packet)
        self.assertEqual(receipt["packet_id"], "PFP-TEST-001")
        self.assertEqual(receipt["receipt"]["code_status"], "PASS")
        self.assertEqual(receipt["authority_effect"], "None")

    def test_gtla_swarm_self_review(self):
        activities = [
            {"agent": "test-agent-1", "action": "code_demo", "gtla_compliant": True},
            {
                "agent": "test-agent-2",
                "action": "non_compliant_act",
                "gtla_compliant": False,
                "relevant_skill": "paper-improver",
            },
        ]
        report = self.engine.run_gtla_swarm_self_review(activities)
        self.assertEqual(report["authority_effect"], "None")
        self.assertEqual(report["gtla_violations"], 1)
        self.assertEqual(report["gtla_status"], "AUDIT_REQUIRED")
        self.assertTrue(report["auto_oe_autop_handoff"]["has_recommendations"])


if __name__ == "__main__":
    unittest.main()

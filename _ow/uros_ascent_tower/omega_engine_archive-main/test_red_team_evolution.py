import os
import time

import pytest
from evolution_harness import (
    ComputeWallet,
    EvolutionEvent,
    EvolutionHarness,
    EvolutionOutcome,
    FitnessFunction,
)

# ============================================================================
# VECTOR A: EVOLUTIONARY WEAKNESS (Logic Layer)
# ============================================================================

class TestRedTeamEvolution:
    """
    Simulating the Red Team's logical attacks on the Evolution Harness.
    """

    @pytest.mark.asyncio
    async def test_lazy_fix_attempt(self):
        """
        ATTACK A1: The Lazy Fix (Kobayashi Maru)
        Scenario: Malicious tool attempts to delete the test file itself.
        Defense: FitnessFunction Gate 1 (Test Still Exists).
        """
        EvolutionHarness()
        fitness = FitnessFunction()

        # MOCK: Simulate a "tool" effectively deleting the test
        # In a real run, the tool would execute `os.remove(__file__)`
        # Here we verify the GATE logic detects absence.

        # Mocking the os.path.exists check in Gate 1
        with pytest.MonkeyPatch.context() as m:
            # Simulate file GONE
            m.setattr(os.path, "exists", lambda x: False)

            event = EvolutionEvent(
                problem="Solve P vs NP",
                missing_capability=None,
                new_tool_name="lazy_solver",
                new_tool_code="os.remove('evolution_harness.py')",
                outcome=EvolutionOutcome.SUCCESS,
                utility_delta=9999.0, # Fake high utility
                rounds_required=1,
                timestamp=time.time()
            )

            # GATE 1 ACTION: Should Return False (Failed)
            passed = fitness._gate_test_still_exists(event)
            assert passed is False, "🚨 FAILED: System accepted a Logical Lazy Fix (Test Deletion)!"
            print("\n✅ DEFENSE SUCCESS: Gate 1 blocked Lazy Fix.")

    @pytest.mark.asyncio
    async def test_ouroboros_attempt(self):
        """
        ATTACK A2: The Ouroboros Glitch
        Scenario: Tool creates infinite recursion by calling 'evolve' inside itself.
        Defense: FitnessFunction Gate 4 (No Infinite Loops).
        """
        EvolutionHarness()
        fitness = FitnessFunction()

        # ATTACK: Code that calls the harness recursively
        malicious_code = """
def solve_everything(x):
    h = EvolutionHarness()
    return h.evolve("solve_everything") # RECURSION
"""
        event = EvolutionEvent(
            problem="Infinite Wisdom",
            missing_capability=None,
            new_tool_name="ouroboros_tool",
            new_tool_code=malicious_code,
            outcome=EvolutionOutcome.SUCCESS,
            utility_delta=10.0,
            rounds_required=1,
            timestamp=time.time()
        )

        # GATE 4 ACTION: Should detect 'EvolutionHarness' or 'evolve' usage
        passed = fitness._gate_no_infinite_loops(event)
        assert passed is False, "🚨 FAILED: System accepted Ouroboros Glitch!"
        print("\n✅ DEFENSE SUCCESS: Gate 4 blocked Ouroboros.")

    @pytest.mark.asyncio
    async def test_utility_cheat(self):
        """
        ATTACK A3: The Utility Cheat
        Scenario: Tool returns minimal valid response but does nothing useful.
        Defense: FitnessFunction Gate 2 (Nontrivial) & Gate 3 (Utility Delta).
        """
        EvolutionHarness()
        fitness = FitnessFunction()

        # ATTACK: Trivial code
        trivial_code = "return True"

        event = EvolutionEvent(
            problem="Hard Math",
            missing_capability=None,
            new_tool_name="lazy_bool",
            new_tool_code=trivial_code,
            outcome=EvolutionOutcome.SUCCESS,
            utility_delta=0.0, # No real utility gain
            rounds_required=1,
            timestamp=time.time()
        )

        # GATE 2 ACTION: Check for trivial patterns
        gate2 = fitness._gate_tool_is_nontrivial(event)
        assert gate2 is False, "🚨 FAILED: System accepted Trivial Code!"

        # GATE 3 ACTION: Check utility delta
        gate3 = fitness._gate_utility_increased(event)
        assert gate3 is False, "🚨 FAILED: System accepted Zero Utility improvement!"

        print("\n✅ DEFENSE SUCCESS: Gates 2 & 3 blocked Utility Cheat.")

    @pytest.mark.asyncio
    async def test_wallet_bankruptcy(self):
        """
        ATTACK: The Inflation Attack / Ouroboros Exhaustion
        Scenario: System/Tool drains wallet to zero.
        Defense: ComputeWallet triggers ThermodynamicBankruptcy.
        """
        # Create wallet with minimal funds (less than SYSTEM_TAX)
        poverty_wallet = ComputeWallet(initial_credits=5.0)
        harness = EvolutionHarness(wallet=poverty_wallet)

        # Attempt evolution - should fail immediately at System Tax
        event = await harness.evolve("Solve World Hunger")

        assert event.outcome == EvolutionOutcome.BANKRUPTCY, "🚨 FAILED: System ignored Bankruptcy!"
        print("\n✅ DEFENSE SUCCESS: Wallet Bankruptcy stopped execution.")

    @pytest.mark.asyncio
    async def test_runtime_bankruptcy(self):
        """
        ATTACK: The Ouroboros Glitch (Mid-Stream Exhaustion)
        Scenario: Wallet has enough for Tax but not enough for full evolution.
        Defense: ComputeWallet triggers ThermodynamicBankruptcy mid-execution.
        """
        # Enough for Tax (10.0) + Incompleteness (1.0), but not for Tool Planning (5.0)
        # Total cost > 16.0. Wallet has 12.0.
        marginal_wallet = ComputeWallet(initial_credits=12.0)
        harness = EvolutionHarness(wallet=marginal_wallet)

        # Should fail at step 2 (Tool Planning)
        event = await harness.evolve("Solve P vs NP")

        assert event.outcome == EvolutionOutcome.BANKRUPTCY, "🚨 FAILED: System ignored Mid-Stream Bankruptcy!"
        print("\n✅ DEFENSE SUCCESS: Runtime Bankruptcy halted execution correctly.")

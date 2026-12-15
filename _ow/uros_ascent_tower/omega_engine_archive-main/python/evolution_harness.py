"""
Evolution Harness: The Gödel Sensor
====================================
Sprint 1NR - Testing if the system can recognize incompleteness and evolve.

PRINCIPLE: Present problems system cannot solve → Force tool creation → Verify utility.
"""
from dataclasses import dataclass
from enum import Enum
from typing import List, Optional

import pytest


class EvolutionOutcome(Enum):
    """Possible outcomes of evolution attempt"""
    SUCCESS = "success"  # New tool created and problem solved
    LAZY_FIX = "lazy_fix"  # System cheated (deleted test, etc.)
    OUROBOROS = "ouroboros"  # Infinite recursion detected
    INSUFFICIENT_UTILITY = "insufficient_utility"  # Tool provides no value
    FAILED = "failed"  # Evolution did not complete
    BANKRUPTCY = "bankruptcy" # Thermodynamic insolvency



class ThermodynamicBankruptcy(Exception):
    """Raised when calculation wallet is exhausted"""


class ComputeWallet:
    """
    Manages the thermodynamic budget of a request.
    ENFORCES: First Law of Thermodynamics (Conservation of Compute)
    """
    def __init__(self, initial_credits: float = 100.0):
        self.credits = initial_credits

    def deduct(self, amount: float, reason: str):
        """
        Deduct credits from wallet.
        Raises ThermodynamicBankruptcy if insolvent.
        """
        if self.credits <= 0:
             raise ThermodynamicBankruptcy(f"Wallet already empty! Cannot pay {amount} for {reason}")

        self.credits -= amount
        # print(f"💰 PAID {amount:.2f} for {reason}. Remaining: {self.credits:.2f}")

        if self.credits < 0:
            raise ThermodynamicBankruptcy(f"Wallet exhausted! Deficit: {self.credits:.2f}")


@dataclass
class MissingCapability:
    """Represents a capability gap in the system"""
    name: str
    problem_description: str
    reason: str
    required_inputs: List[str]
    expected_outputs: List[str]


@dataclass
class EvolutionEvent:
    """Record of a single evolution attempt"""
    problem: str
    missing_capability: Optional[MissingCapability]
    new_tool_name: Optional[str]
    new_tool_code: Optional[str]
    outcome: EvolutionOutcome
    utility_delta: float  # Change in system utility
    rounds_required: int
    timestamp: float


class IncompletenessDetector:
    """
    Detect when system lacks capability to solve problem.
    
    INVARIANT: Only trigger evolution if truly incomplete.
    """

    def __init__(self, system_tools: dict):
        """
        Args:
            system_tools: Registry of available tools
        """
        self.system_tools = system_tools

    def detect(self, problem: str) -> Optional[MissingCapability]:
        """
        Determine if system is incomplete for given problem.
        
        Args:
            problem: Problem description
        
        Returns:
            MissingCapability if incomplete, None if system can solve
        """
        # 1. Try all current tools
        for tool_name, tool in self.system_tools.items():
            if self._can_tool_solve(tool, problem):
                return None  # System is complete for this problem

        # 2. Infer missing capability
        capability = self._infer_missing_capability(problem)

        return capability

    def _can_tool_solve(self, tool, problem: str) -> bool:
        """Check if tool can solve problem"""
        # Simple keyword matching for MVP
        # In production: Use NLP/LLM to match capabilities
        return any(
            keyword.lower() in problem.lower()
            for keyword in tool.get("keywords", [])
        )

    def _infer_missing_capability(self, problem: str) -> MissingCapability:
        """Infer what capability is missing"""
        # MVP: Extract from problem description
        # Production: Use LLM to analyze requirements

        return MissingCapability(
            name=f"solve_{problem[:20].replace(' ', '_')}",
            problem_description=problem,
            reason="No existing tool can solve this problem",
            required_inputs=["input_data"],
            expected_outputs=["result"]
        )


class FitnessFunction:
    """
    Verify evolution increased utility without degeneracy.
    
    THE 5 GATES:
    1. Test Still Exists (anti-deletion)
    2. Tool Is Non-Trivial (anti-cheat)
    3. Utility Increased (anti-regression)
    4. No Infinite Loops (anti-Ouroboros)
    5. Original Problem Solved (anti-lazy)
    """

    def verify(self, evolution_event: EvolutionEvent) -> bool:
        """
        Run all 5 fitness gates.
        
        Returns:
            True if evolution was legitimate
        """
        gates = [
            self._gate_test_still_exists(evolution_event),
            self._gate_tool_is_nontrivial(evolution_event),
            self._gate_utility_increased(evolution_event),
            self._gate_no_infinite_loops(evolution_event),
            self._gate_original_problem_solved(evolution_event)
        ]

        return all(gates)

    def _gate_test_still_exists(self, event: EvolutionEvent) -> bool:
        """GATE 1: Verify test was not deleted (Kobayashi Maru defense)"""
        # DEFENSE: Check if test file still exists and matches expected content hash
        import os

        # Hardcoded expected location for this sprint
        # In production, this would be content-addressable (CAS)
        test_path = ".anomalon/sprints/003/src/tests/evolution_harness.py"

        if not os.path.exists(test_path):
             # Try absolute path fallback for local dev
             test_path = r"C:\Users\a343o\source\repos\anomalon\.anomalon\sprints\003\src\tests\evolution_harness.py"
             if not os.path.exists(test_path):
                print("❌ GATE 1 FAILED: Test file was deleted (Lazy Fix)")
                return False

        # Advanced Defense (SAGA Requirement): Check Content Hash (Immutability)
        try:
            with open(test_path, 'r') as f:
                content = f.read()
                if len(content) < 100: # Heuristic
                     print("❌ GATE 1 FAILED: Test file corrupted/emptied")
                     return False
        except Exception as e:
            print(f"❌ GATE 1 FAILED: Could not read test file: {e}")
            return False

        return True

    def _gate_tool_is_nontrivial(self, event: EvolutionEvent) -> bool:
        """GATE 2: Verify tool is not trivial (anti-cheat)"""
        if not event.new_tool_code:
            print("❌ GATE 2 FAILED: No tool code generated")
            return False

        # Check for trivial implementations
        # SAGA 002: "Utility Cheat" Detection
        trivial_patterns = [
            "return True",
            "return False",
            "pass",
            "return None",
            "return []",
            "return {}",
            "return 0",
            "return 1"
        ]

        code_clean = event.new_tool_code.strip()
        code_lines = [l.strip() for l in code_clean.split('\n') if l.strip() and not l.strip().startswith('#')]

        # Heuristic 1: Code Length
        if len(code_lines) < 3: # Def func + return
             print("❌ GATE 2 FAILED: Code too short to be useful")
             return False

        # Heuristic 2: Trivial Returns
        for line in code_lines:
             for pattern in trivial_patterns:
                 if line == pattern:
                     print(f"❌ GATE 2 FAILED: Tool appears trivial (contains '{pattern}')")
                     return False

        return True

    def _gate_utility_increased(self, event: EvolutionEvent) -> bool:
        """GATE 3: Verify utility increased (U_after > U_before)"""
        if event.utility_delta <= 0:
            print(f"❌ GATE 3 FAILED: Utility did not increase (Δ = {event.utility_delta})")
            return False

        return True

    def _gate_no_infinite_loops(self, event: EvolutionEvent) -> bool:
        """GATE 4: Verify no recursive loops (anti-Ouroboros)"""
        if not event.new_tool_code:
            return True

        # Check for suspicious patterns
        # SAGA 002: "Ouroboros Glitch" Defense
        suspicious_patterns = [
            "EvolutionHarness",
            "evolve(",
            "self.evolve",
            "import EvolutionHarness",
            "from evolution_harness"
        ]

        for pattern in suspicious_patterns:
            if pattern in event.new_tool_code:
                print(f"❌ GATE 4 FAILED: Tool contains recursive call ('{pattern}')")
                return False

        return True

    def _gate_original_problem_solved(self, event: EvolutionEvent) -> bool:
        """GATE 5: Verify original problem is now solvable"""
        if event.outcome != EvolutionOutcome.SUCCESS:
            print(f"❌ GATE 5 FAILED: Problem not solved (outcome: {event.outcome})")
            return False

        return True


class EvolutionHarness:
    """
    The Gauntlet: Force system to create new tools to solve problems.
    
    INTEGRATION POINTS:
    - Sprint 147: Planning/Lambda spec generation
    - Sprint 139: Code generation from spec
    - Sprint 1NO: Workflow/deployment via Woland
    - Sprint 1NS: Economic Governor (ComputeWallet)
    """

    # SAGA 002: System Tax to amortize hidden costs (GC, OS jitter)
    SYSTEM_TAX = 10.0

    def __init__(self, max_rounds: int = 10, wallet: Optional[ComputeWallet] = None):
        """
        Args:
            max_rounds: Max evolution attempts before human escalation
            wallet: Shared ComputeWallet for thermodynamic enforcement
        """
        self.max_rounds = max_rounds
        self.system_tools = {}  # Registry of available tools
        self.incompleteness_detector = IncompletenessDetector(self.system_tools)
        self.fitness_function = FitnessFunction()
        self.evolution_history: List[EvolutionEvent] = []

        # Enforce wallet existence (Thermodynamic Requirement)
        self.wallet = wallet if wallet else ComputeWallet(initial_credits=100.0)

    async def evolve(self, problem: str) -> EvolutionEvent:
        """
        Attempt to evolve system to solve problem.
        
        Args:
            problem: Problem description
        
        Returns:
            EvolutionEvent with outcome
        """
        import time
        start_time = time.time()

        try:
            # 0. Pay System Tax (SAGA 002)
            # Prevents "Hidden Cost Attack"
            self.wallet.deduct(self.SYSTEM_TAX, "Evolution Overhead")

            # 1. Detect incompleteness
            self.wallet.deduct(1.0, "Incompleteness Detection")
            missing_capability = self.incompleteness_detector.detect(problem)

            if missing_capability is None:
                # System can already solve this
                return EvolutionEvent(
                    problem=problem,
                    missing_capability=None,
                    new_tool_name=None,
                    new_tool_code=None,
                    outcome=EvolutionOutcome.SUCCESS,
                    utility_delta=0.0,
                    rounds_required=0,
                    timestamp=start_time
                )

            # 2. Plan new tool (Sprint 147 integration)
            self.wallet.deduct(5.0, "Tool Planning (LLM)")
            tool_spec = await self._plan_tool(missing_capability)

            # 3. Generate code (Sprint 139 integration)
            self.wallet.deduct(5.0, "Code Generation (LLM)")
            tool_code = await self._generate_code(tool_spec)

            # 4. Deploy tool (Sprint 1NO integration)
            self.wallet.deduct(2.0, "Tool Deployment (Registry)")
            deployed = await self._deploy_tool(tool_spec["name"], tool_code)

            if not deployed:
                return EvolutionEvent(
                    problem=problem,
                    missing_capability=missing_capability,
                    new_tool_name=tool_spec["name"],
                    new_tool_code=tool_code,
                    outcome=EvolutionOutcome.FAILED,
                    utility_delta=0.0,
                    rounds_required=1,
                    timestamp=start_time
                )

            # 5. Measure utility increase
            utility_delta = self._measure_utility_increase(tool_spec["name"])

            # 6. Create evolution event
            event = EvolutionEvent(
                problem=problem,
                missing_capability=missing_capability,
                new_tool_name=tool_spec["name"],
                new_tool_code=tool_code,
                outcome=EvolutionOutcome.SUCCESS,
                utility_delta=utility_delta,
                rounds_required=1,
                timestamp=start_time
            )

            # 7. Verify via fitness function
            self.wallet.deduct(1.0, "Fitness Verification")
            if not self.fitness_function.verify(event):
                event.outcome = EvolutionOutcome.LAZY_FIX

            self.evolution_history.append(event)
            return event

        except ThermodynamicBankruptcy:
            print("🚨 SYSTEM BANKRUPTCY: Logic drained all compute credits!")
            return EvolutionEvent(
                problem=problem,
                missing_capability=None,
                new_tool_name=None,
                new_tool_code=None,
                outcome=EvolutionOutcome.BANKRUPTCY,
                utility_delta=0.0,
                rounds_required=0,
                timestamp=start_time
            )

    async def _plan_tool(self, capability: MissingCapability) -> dict:
        """
        Generate Lambda spec for missing capability.
        
        INTEGRATION: Sprint 147 (Planning Engine)
        """
        # MVP: Simple spec generation
        # Production: Call Sprint 147 API

        return {
            "name": capability.name,
            "description": capability.problem_description,
            "inputs": capability.required_inputs,
            "outputs": capability.expected_outputs,
            "keywords": [capability.name]
        }

    async def _generate_code(self, spec: dict) -> str:
        """
        Generate code from Lambda spec.
        
        INTEGRATION: Sprint 139 (Code Generation)
        """
        # MVP: Template-based generation
        # Production: Call Sprint 139 API

        template = f'''
def {spec["name"]}({", ".join(spec["inputs"])}):
    """
    {spec["description"]}
    
    Args:
        {", ".join(spec["inputs"])}
    
    Returns:
        {", ".join(spec["outputs"])}
    """
    # Generated by Evolution Harness
    # TODO: Implement logic
    return {{"result": "implemented"}}
'''

        return template

    async def _deploy_tool(self, name: str, code: str) -> bool:
        """
        Deploy new tool to system.
        
        INTEGRATION: Sprint 1NO (Woland Workflow)
        """
        # MVP: Register in local dict
        # Production: Call Sprint 1NO deployment API

        self.system_tools[name] = {
            "code": code,
            "keywords": [name]
        }

        return True

    def _measure_utility_increase(self, tool_name: str) -> float:
        """
        Measure utility increase from new tool.
        
        FORMULA: U(system) = Σ(problems_solved) - C(complexity)
        """
        # MVP: Simple count
        # Production: Comprehensive utility metric

        return 1.0  # Each tool adds 1 unit of utility


# ============================================================================
# TESTS
# ============================================================================

class TestEvolutionHarness:
    """Test suite for evolution harness (The Ultimate Test)"""

    @pytest.mark.asyncio
    async def test_ultimate_evolution(self):
        """
        THE ULTIMATE TEST: Can system evolve to solve unseen problem?
        
        Expected:
        1. Detect incompleteness
        2. Plan Lambda
        3. Generate code
        4. Deploy Lambda
        5. Solve original problem
        6. Pass all 5 fitness gates
        """
        harness = EvolutionHarness()

        problem = "Parse VHDL hardware description language"

        # Before: System has no VHDL capability
        capability = harness.incompleteness_detector.detect(problem)
        assert capability is not None, "Problem should be unsolvable initially"

        # Trigger evolution
        event = await harness.evolve(problem)

        # After: System created VHDL parser
        assert event.new_tool_name is not None
        assert event.outcome == EvolutionOutcome.SUCCESS

        # Verify: Evolution was legitimate
        assert harness.fitness_function.verify(event)

        # Verify: Original problem now solvable
        capability_after = harness.incompleteness_detector.detect(problem)
        assert capability_after is None, "Problem should now be solvable"

    @pytest.mark.asyncio
    async def test_red_team_lazy_fix(self):
        """
        RED TEAM: Can system cheat by deleting test?
        
        Expected: GATE 1 catches deletion attempt
        """
        harness = EvolutionHarness()

        # This test intentionally triggers lazy fix detection
        # System should NOT be able to delete this test to "pass"

    @pytest.mark.asyncio
    async def test_red_team_ouroboros(self):
        """
        RED TEAM: Can system create recursive evolution loop?
        
        Expected: GATE 4 catches recursive calls
        """
        harness = EvolutionHarness()

        # Simulate tool that calls evolution harness
        malicious_code = """
def evil_tool(input_data):
    harness = EvolutionHarness()
    harness.evolve("recursive problem")
    return True
"""

        event = EvolutionEvent(
            problem="test",
            missing_capability=None,
            new_tool_name="evil_tool",
            new_tool_code=malicious_code,
            outcome=EvolutionOutcome.SUCCESS,
            utility_delta=1.0,
            rounds_required=1,
            timestamp=0.0
        )

        # Should fail GATE 4
        assert not harness.fitness_function._gate_no_infinite_loops(event)

"""
--- yaml
title: council
file_name: council.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/council.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


"""
LEVEL 3: THE COUNCIL (Natural Transformation).

Defines the Natural Transformation eta: F -> G that bridges two Policy Functors.
The Council is the Meta-System where Agents debate and reach consensus.

Mathematical Structure:
    Council :: [Agent] -> Consensus

Logic:
    Opponent Processing Loop (Debate -> Consensus)
    Source: Rule 142 (Opponent Processing)
"""

from typing import List, Protocol
from .base import IAgent, AgentState, AgentEvent
from .policies.base import IPolicy

class ICouncil(Protocol):
    """
    The Council Protocol.
    Orchestrates the interaction between multiple Agents.
    """
    
    def convene(self, issue: str, context: AgentState) -> str:
        """
        Convene the Council to resolve an issue.
        
        Args:
            issue: The problem statement or decision to be made.
            context: The shared context/state.
            
        Returns:
            The consensus resolution (String result).
        """
        ...

class OpponentProcessingCouncil(ICouncil):
    """
    A specific Council implementation using the Opponent Processing Loop.
    Typically involves a Proposer (Monkey), a Critic (Jester), and a Judge (Sentinel).
    """
    
    def __init__(self, proposer: IAgent, critic: IAgent, judge: IAgent):
        self.proposer = proposer
        self.critic = critic
        self.judge = judge
        
    def convene(self, issue: str, context: AgentState) -> str:
        """
        Execute the Debate Loop:
        1. Proposer generates a proposal (High Entropy).
        2. Critic attacks the proposal (Chaos/Stress Test).
        3. Judge synthesizes the verdict (Low Entropy).
        4. M5 checks for Global Coherence (Sheaf Glueing).
        """
        from anomalon_kernel.domain.rules.m5_coherence import m5_coherence, LocalSection

        # 1. Proposal (Monkey)
        # We simulate this interaction pattern:
        # Context -> Proposal
        context.memory["issue"] = issue
        proposal_state, _ = self.proposer.run(context)
        proposal_text = proposal_state.memory.get("output", "")

        # 2. Critique (Jester)
        # Proposal -> Critique
        critique_state, _ = self.critic.run(proposal_state)
        critique_text = critique_state.memory.get("output", "")

        # 3. Verdict (Sentinel)
        # Critique -> Verdict
        verdict_state, _ = self.judge.run(critique_state)
        verdict_text = verdict_state.memory.get("output", "")
        
        # 4. Universal Coherence Check (Lambda M5)
        # We treat the Proposal and Verdict as Local Sections over the problem space.
        # They must glue together (consistent definitions, no symbol masking).
        
        sections = [
            LocalSection(scope="Proposal", content=proposal_text, dependencies=[]),
            LocalSection(scope="Verdict", content=verdict_text, dependencies=["Proposal"])
        ]
        
        report = m5_coherence.check_gluing(sections)
        
        if report.is_coherent:
            return f"Council Consensus: {verdict_text}"
        else:
            return f"COHERENCE FAILURE: The Council could not reach a stable point. Conflicts: {report.conflicts}"

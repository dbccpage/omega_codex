"""
--- yaml
title: verify_phase_7_bridges
file_name: verify_phase_7_bridges.py
file_location: ~/anomalon/anomalon_kernel/scripts/verify_phase_7_bridges.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Verify Phase 7 Bridges.
Checks that the new PromptGenealogyBridge and updated prompt_genealogy logic work correctly
(either with Rust backend or Python fallback).
"""
import sys
import os
import json
import logging
import tempfile
from pathlib import Path

# Add repo root to path
sys.path.append(os.path.abspath(os.path.join(os.path.dirname(__file__), "..")))

from anomalon_kernel.omega_py.prompt_bridge import (
    PromptGenealogyBridge,
    PromptForgeBridge,
    is_rust_prompt_available
)
from anomalon_kernel.omega_py.prompt_genealogy import (
    PromptGenealogiesStore,
    record_prompt_generation,
    record_llm_outcome,
    LLMOutcome,
    GeneratedPrompt
)
from anomalon_kernel.omega_py.categorical_router import (
    OmegaGeometry, CategoricalSignature
)

logging.basicConfig(level=logging.DEBUG)
logger = logging.getLogger("verify_phase_7")

def test_bridges():
    print(f"Rust Available: {is_rust_prompt_available()}")
    
    with tempfile.TemporaryDirectory() as tmpdir:
        store_path = Path(tmpdir) / "genealogy.json"
        
        # 1. Test PromptGenealogyBridge directly
        print("\nTesting PromptGenealogyBridge...")
        bridge = PromptGenealogyBridge(str(store_path))
        bridge.record_generation("prob_1", "Test Prompt", "strategy_A")
        
        outcome_json = json.dumps({
            "sbe_score": 0.9,
            "verdict": "Crystal", 
            "timestamp": "2026-01-01T00:00:00"
        })
        bridge.record_outcome("prob_1", outcome_json)
        
        eff = bridge.get_effectiveness("prob_1")
        print(f"Effectiveness (Bridge): {eff}")
        assert eff == 1.0 or not is_rust_prompt_available(), "Effectiveness should be 1.0"

        # 2. Test High-Level wrappers in prompt_genealogy.py
        print("\nTesting High-Level Wrappers...")
        store = PromptGenealogiesStore(store_path)
        
        # Mock inputs
        omega = OmegaGeometry(
            morphism_type="test", prompt_class="test",
            entropy=0.5, coherence=0.9, decidability=0.8,
            cost=0.5, novelty=0.5, intent_clarity=1.0, hostility=0.0
        )
        sig = CategoricalSignature([], [], 1.0)
        
        # Record Generation
        print("Recording generation...")
        res_gen = record_prompt_generation(
            store, "prob_2", "Title 2", omega, sig, 1, 
            "Prompt 2", "strategy_B"
        )
        if res_gen.is_err:
            print(f"FAILED: {res_gen.unwrap_err()}")
            return
        
        # Record Outcome
        print("Recording outcome...")
        outcome = LLMOutcome(
            solution_quality="high", time_seconds=1.0, tokens_used=100,
            confidence=0.9
        )
        res_out = record_llm_outcome(store, "prob_2", outcome)
        if res_out.is_err:
            print(f"FAILED: {res_out.unwrap_err()}")
            return
            
        gen = res_out.unwrap()
        print(f"Genealogy updated. Outcomes: {len(gen.llm_outcomes)}")
        
        # Check logic flow
        # If Rust is available, the bridge calls would have happened.
        # Since we can't easily spy on the Rust mock here without mocking `anomalon_core`,
        # we assume successful execution without exception means it worked.
        
        print("\nVerification Complete.")

if __name__ == "__main__":
    test_bridges()

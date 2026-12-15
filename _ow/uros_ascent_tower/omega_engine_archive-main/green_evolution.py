"""
--- yaml
title: green_evolution
file_name: green_evolution.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/green_evolution.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


"""
GREEN EVOLUTION: ENGINE SYNTHESIS
=================================
Evolves new Engines from Stimulus.
Reads: .gemini/antigravity/brain/.../calculus_stimulus.md
Writes: anomalon_kernel/application/engines/calculus_engine.py

Usage:
    python green_evolution.py --mission "calculus_stimulus.md"
"""

import sys
import os
import argparse
import asyncio
from pathlib import Path
import importlib.util

# Add repo root to path
sys.path.append(os.getcwd())

from anomalon_kernel.application.services.retinue.model_router import ModelRouter, CosmicTier

BRAIN_DIR = Path(r"C:\Users\a343o\.gemini\antigravity\brain\9154e675-f65a-4cd6-a0d8-d8eea5035651")

async def main():
    parser = argparse.ArgumentParser(description="Green Evolution Engine")
    parser.add_argument("--mission", type=str, required=True, help="Stimulus Filename")
    args = parser.parse_args()

    stimulus_path = BRAIN_DIR / args.mission
    if not stimulus_path.exists():
        print(f"FATAL: Stimulus not found at {stimulus_path}")
        sys.exit(1)

    prompt_text = stimulus_path.read_text(encoding="utf-8")
    router = ModelRouter(force_local=True)

    print(f"🟢 GREEN AGENT: Evolving Engine from '{args.mission}'...")
    
    # 1. GREEN PHASE: ARCHITECTING
    system_prompt = """
    You are the DEMIURGE (Green Agent).
    Your goal is to SYNTHESIZE a new Python Engine.
    
    CRITICAL INSTRUCTIONS:
    1. Output ONLY valid Python code.
    2. Define a class `CalculusEngine`.
    3. Method `solve(expression: str) -> str` must be implemented.
    4. USE `sympy`:
       - Import `symbols`, `sympify`, `diff`, `integrate`, `sin`, `cos`, `exp`.
       - Define `x = symbols('x')` as a class attribute or global.
       - Use `sympify(expression, locals={'x': x, 'diff': diff, 'integrate': integrate})` to parse strings safely.
    5. DO NOT include top-level `print()` statements or example calls. The code must be a library.
    """
    
    user_message = "STIMULUS:\n" + prompt_text + """
    
    TASK:
    Generate `calculus_engine.py` containing `class CalculusEngine`.
    Methods should handle `diff(...)` and `integrate(...)` strings.
    
    EXAMPLE:
    from sympy import symbols, sympify, diff, integrate, sin, cos, exp
    
    class CalculusEngine:
        def __init__(self):
            self.x = symbols('x')
            self.context = {'x': self.x, 'diff': diff, 'integrate': integrate, 'sin': sin, 'cos': cos, 'exp': exp}
            
        def solve(self, expression: str) -> str:
            try:
                # Logic to parse and execute
                expr = sympify(expression, locals=self.context)
                return str(expr)
            except Exception as e:
                return f"Error: {e}"
    """
    
    print("... Dreaming of Fluxions ...")
    result = await router.invoke(
        tier=CosmicTier.WOLAND, # Reasoning Agent (Better instruction following?)
        system_prompt=system_prompt,
        user_message=user_message
    )
    
    if result.is_err:
        print(f"❌ EVOLUTION FAILED: {result.unwrap_err()}")
        sys.exit(1)
        
    code = result.unwrap()
    
    # Robust Extraction
    if "```python" in code:
        code = code.split("```python")[1].split("```")[0]
    elif "```" in code:
        code = code.split("```")[1].split("```")[0]
    
    # Final cleanup
    lines = [l for l in code.splitlines() if not l.strip().startswith("Note:")] # Remove trailing notes
    code = "\n".join(lines)
    
    # GENETIC REPAIR: Auto-Inject Imports
    if "from sympy" not in code:
        print("🔧 REPAIR: Injecting missing SymPy imports...")
        code = "from sympy import symbols, sympify, diff, integrate, sin, cos, exp\n\n" + code
        
    target_file = Path("anomalon_kernel/application/engines/calculus_engine.py")
    target_file.parent.mkdir(parents=True, exist_ok=True)
    target_file.write_text(code, encoding="utf-8")
    
    print(f"✅ Engine Synthesized: {target_file}")
    print("---------------------------------------------------")
    print(code[:500] + "...")
    print("---------------------------------------------------")
    
    # 2. VERIFICATION PHASE: RUNNING THE ENGINE
    print("\n🔵 BLUE AGENT: Verifying Engine ...")
    
    try:
        # Dynamic Import
        spec = importlib.util.spec_from_file_location("calculus_engine", target_file)
        module = importlib.util.module_from_spec(spec)
        sys.modules["calculus_engine"] = module
        spec.loader.exec_module(module)
        
        engine = module.CalculusEngine()
        
        test_cases = [
            "diff(3*x**3 + 2*x**2 - 5*x + 7, x)",
            "diff(sin(x)*cos(x), x)",
            "integrate(4*x**3 - 2*x, x)"
        ]
        
        for case in test_cases:
            try:
                print(f"   Input: {case}")
                output = engine.solve(case)
                print(f"   Output: {output}")
            except Exception as e:
                print(f"   ⚠️ Runtime Error on '{case}': {e}")
                
    except Exception as e:
        print(f"❌ Verification Failed: {e}")
        # print stack trace?

if __name__ == "__main__":
    asyncio.run(main())

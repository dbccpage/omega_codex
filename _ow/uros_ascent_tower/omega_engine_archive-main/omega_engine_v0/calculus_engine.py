"""
--- yaml
title: calculus_engine
file_name: calculus_engine.py
file_location: ~/anomalon/anomalon_kernel/application/engines/calculus_engine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from sympy import symbols, sympify, diff, integrate, sin, cos, exp
from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineOutput

class CalculusEngine(Engine):
    """
    Symbolic computation engine for calculus operations using SymPy.
    """
    
    name = "calculus_engine"
    
    def __init__(self):
        super().__init__()
        self.x = symbols('x')
        # Setup restricted environment for safe evaluation
        self.context = {
            'x': self.x,
            'diff': diff,
            'integrate': integrate,
            'sin': sin,
            'cos': cos,
            'exp': exp,
            'symbols': symbols
        }
        
    async def process(self, input: EngineInput) -> EngineOutput:
        try:
            # Extract expression from input
            expression = input.content
            if isinstance(expression, dict):
                expression = expression.get("expression") or expression.get("content")
            
            if not expression or not isinstance(expression, str):
                return EngineOutput(
                    request_id=input.request_id,
                    result="Error: No valid expression provided.",
                    success=False
                )

            # Execute
            # Note: sympify uses eval, so context restriction is important but not full sandbox.
            # In a real environment, we'd use a parser.
            expr = sympify(expression, locals=self.context)
            result_str = str(expr)
            
            return EngineOutput(
                request_id=input.request_id,
                result=result_str,
                success=True
            )
            
        except Exception as e:
            return EngineOutput(
                request_id=input.request_id,
                result=f"Error processing '{expression}': {str(e)}",
                success=False
            )
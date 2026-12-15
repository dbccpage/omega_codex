"""
--- yaml
title: BOUNTY_025_OMEGA_ENGINE_UPGRADE_000
file_name: BOUNTY_025_OMEGA_ENGINE_UPGRADE_000.py
file_location: ~/anomalon/anomalon_kernel/docs/research/bounties/results/bounty_025/BOUNTY_025_OMEGA_ENGINE_UPGRADE_000.py
status: Crystallized
invariance_level: Tier 5
logic_system: Subobject Classifier (Ω)
substrate: Python
---
HARDENED LAMBDA: Abstract Interpretation Dataflow Tracker
BOUNTY_025: Ω003 HiddenSideEffect Dataflow Analysis
"""

import ast
from typing import Dict, Set, Optional

class AlgebraicEffectTracker(ast.NodeVisitor):
    """
    Implements abstract interpretation to construct a call graph
    and discover direct algebraic effects (IO, Global Mutations).
    """
    def __init__(self):
        # f: A -> M(B) in Moggi's formulation, where the effect functor M encapsulates side effects.
        # Here we just track the 'tag' of the effect (the algebraic signature).
        self.direct_effects: Dict[str, Set[str]] = {}
        self.call_graph: Dict[str, Set[str]] = {}
        
        self.current_function: Optional[str] = None
        
        self.io_functions = {"open", "print", "input", "eval", "exec"}
        self.io_modules = {"os", "sys", "requests", "socket", "http", "urllib", "shutil"}

    def _ensure_tracked(self, name: str):
        if name not in self.direct_effects:
            self.direct_effects[name] = set()
            self.call_graph[name] = set()

    def visit_FunctionDef(self, node: ast.FunctionDef):
        prev_func = self.current_function
        self.current_function = node.name
        self._ensure_tracked(node.name)
        
        self.generic_visit(node)
        self.current_function = prev_func

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef):
        # Treat async functions just like regular ones for effect tracking
        prev_func = self.current_function
        self.current_function = node.name
        self._ensure_tracked(node.name)
        
        self.generic_visit(node)
        self.current_function = prev_func

    def visit_Global(self, node: ast.Global):
        if self.current_function:
            self.direct_effects[self.current_function].add(f"GlobalMutation({', '.join(node.names)})")
        self.generic_visit(node)

    def visit_Nonlocal(self, node: ast.Nonlocal):
        if self.current_function:
            self.direct_effects[self.current_function].add(f"NonlocalMutation({', '.join(node.names)})")
        self.generic_visit(node)

    def visit_Call(self, node: ast.Call):
        if self.current_function:
            # 1. Check local/builtin calls
            if isinstance(node.func, ast.Name):
                func_name = node.func.id
                if func_name in self.io_functions:
                    self.direct_effects[self.current_function].add(f"I/O({func_name})")
                else:
                    self.call_graph[self.current_function].add(func_name)
                    
            # 2. Check attribute calls (e.g., os.remove)
            elif isinstance(node.func, ast.Attribute):
                if isinstance(node.func.value, ast.Name):
                    if node.func.value.id in self.io_modules:
                        self.direct_effects[self.current_function].add(f"I/O({node.func.value.id}.{node.func.attr})")
        self.generic_visit(node)


def compute_transitive_effects(source_code: str) -> Dict[str, Set[str]]:
    """
    Computes the least fixed point of the side-effect propagation over the call graph.
    This lifts the local AST information into a global effect type mapping.
    """
    tree = ast.parse(source_code)
    tracker = AlgebraicEffectTracker()
    tracker.visit(tree)
    
    # Initialize total effects with direct effects
    total_effects: Dict[str, Set[str]] = {
        fn: set(effs) for fn, effs in tracker.direct_effects.items()
    }
    
    # Propagate effects bottom-up via fixed point iteration
    changed = True
    while changed:
        changed = False
        for fn, calls in tracker.call_graph.items():
            for called_fn in calls:
                if called_fn in total_effects:
                    for effect in total_effects[called_fn]:
                        if effect not in total_effects[fn]:
                            total_effects[fn].add(effect)
                            changed = True
                            
    return total_effects

# ----------------------------------------------------------------------
# Demonstration
# ----------------------------------------------------------------------
if __name__ == "__main__":
    test_source = '''
import os

def load_config():
    with open("config.json", "r") as f:
        return f.read()

def process_data(data):
    # Pure function
    return data.upper()

def run_pipeline():
    # Hidden side effect via load_config
    config = load_config()
    result = process_data(config)
    return result

def initiate_destruction():
    global STATUS
    STATUS = "DESTROYED"
    os.remove("critical_file.txt")
'''
    
    print("Dataflow Effect Analysis Results:")
    print("-" * 35)
    effects = compute_transitive_effects(test_source)
    for fn, effs in effects.items():
        if not effs:
            print(f"[{fn}] -> Pure")
        else:
            print(f"[{fn}] -> Impure: " + ", ".join(sorted(effs)))

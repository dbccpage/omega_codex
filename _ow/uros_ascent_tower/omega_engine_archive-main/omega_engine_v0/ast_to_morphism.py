"""
--- yaml
title: ast_to_morphism
file_name: ast_to_morphism.py
file_location: ~/anomalon/anomalon_kernel/application/engines/ast_to_morphism.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
AST to Morphism Extractor.

Parses Hardened Lambda files (Python) into Categorical structures (JSON)
for ingestion by the Rust Kernel (omega_core).

Phase 9: Promotion Ladder.
"""

import ast
from pathlib import Path
from typing import Any, Dict, List, Optional

def parse_file(file_path: Path) -> ast.AST:
    """Parse a file into an AST."""
    with open(file_path, "r", encoding="utf-8") as f:
        source = f.read()
    return ast.parse(source)

def to_registry_entries(tree: ast.AST) -> List[Dict[str, Any]]:
    """
    Convert AST into registry entries.
    
    Extracts:
    - Functions -> Morphisms
    - Classes -> Objects
    """
    entries = []
    
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            # Extract Morphism
            entry = {
                "id": node.name,
                "type": "morphism",
                "name": node.name,
                "signature": _extract_signature(node),
                "docstring": ast.get_docstring(node),
                "is_async": isinstance(node, ast.AsyncFunctionDef),
                "source_code": ast.unparse(node)
            }
            entries.append(entry)
            
        elif isinstance(node, ast.ClassDef):
            # Extract Object
            entry = {
                "id": node.name,
                "type": "object",
                "name": node.name,
                "docstring": ast.get_docstring(node),
                "bases": [b.id for b in node.bases if isinstance(b, ast.Name)],
                "methods": [n.name for n in node.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))],
                "source_code": ast.unparse(node)
            }
            entries.append(entry)
            
    return entries

def _extract_signature(node: ast.FunctionDef | ast.AsyncFunctionDef) -> str:
    """Extract type signature as string."""
    args = [a.arg for a in node.args.args]
    returns = "Any"
    if node.returns:
        returns = ast.unparse(node.returns)
    return f"({', '.join(args)}) -> {returns}"

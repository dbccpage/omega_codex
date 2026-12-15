"""
--- yaml
title: k1_invariant
file_name: k1_invariant.py
file_location: ~/anomalon/anomalon_kernel/domain/rules/k1_invariant.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
KERNEL-1: Invariant Extraction (The Noether Engine).

This Lambda implements the Logic of Conservation.
It extracts "What Must Not Change" from a given context.

Mapping:
- Identifying symmetries -> Extracting Invariants.
- "Don't break X" -> Invariant(X).
"""

from typing import List, Protocol, Set
from dataclasses import dataclass, field
import re

@dataclass(frozen=True)
class Invariant:
    """A single property that must be conserved under transformation."""
    name: str
    description: str
    strength: float = 1.0 # 0.0 to 1.0 (Soft to Hard)

@dataclass
class InvariantSet:
    """A collection of invariants forming a conservation law."""
    laws: List[Invariant] = field(default_factory=list)

    def add(self, invariant: Invariant):
        self.laws.append(invariant)
        
    def __len__(self) -> int:
        return len(self.laws)

class InvariantExtractor(Protocol):
    def extract(self, text: str) -> InvariantSet: ...

# Rust Integration
try:
    from anomalon_core import (  # type: ignore[import-not-found]
        extract_invariants as rust_extract_invariants,
        Invariant as RustInvariant
    )
    RUST_AVAILABLE = True
except ImportError:
    RUST_AVAILABLE = False

class NoetherEngine:
    """
    Standard implementation of Invariant Extractor.
    Uses Rust acceleration if available ('omega_core'), otherwise pure Python.
    """
    
    def extract(self, text: str) -> InvariantSet:
        if RUST_AVAILABLE:
            try:
                rust_laws = rust_extract_invariants(text)
                return InvariantSet(laws=rust_laws)
            except Exception as e:
                print(f"Rust K1 Error: {e}. Falling back to Python.")
                pass
        
        invariants = InvariantSet()
        
        # Heuristic 1: Explicit "Must" constraints
        must_matches = re.findall(r"must (?:be|have|not|conserve|preserve|handle) ([^.,\n]+)", text, re.IGNORECASE)
        for match in must_matches:
            invariants.add(Invariant(
                name=f"Constraint: {match.strip()}",
                description=f"The system must {match.strip()}"
            ))
            
        # Heuristic 2: "Invariant" keyword
        inv_matches = re.findall(r"\binvariant\b:?\s*([^.,\n]+)", text, re.IGNORECASE)
        for match in inv_matches:
            invariants.add(Invariant(
                name=f"Explicit: {match.strip()}",
                description=match.strip()
            ))

        # Heuristic 3: "Fixed" keyword
        # Handle "Fixed Point: X" or "Fixed X"
        fixed_matches = re.findall(r"fixed(?:\s+point)?(?:\s*:\s*)?([^.,\n]+)", text, re.IGNORECASE)
        for match in fixed_matches:
            match_clean = match.strip()
            if not match_clean: continue
            invariants.add(Invariant(
                name=f"Fixed Point: {match_clean}",
                description=f"{match_clean} remains fixed under transformation."
            ))
            
        return invariants

# Re-Initialize Singleton
noether = NoetherEngine()

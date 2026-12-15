"""
--- yaml
title: categorical_router
file_name: categorical_router.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/router/categorical_router.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
CATEGORICAL ROUTER (The Meta-Loop).

This module implements the logic to translate "Plain English" intent 
into "Category Theoretic" instructions.

It uses the `invariant_lexicon.md` as its source of truth.
"""

from typing import List, Optional, Tuple
from dataclasses import dataclass
from pathlib import Path
import re

@dataclass
class CategoricalSignature:
    """The Category Theory representation of a user's intent."""
    source_concept: str      # E.g., "Convert X to Y"
    theoretic_equivalent: str # E.g., "Construct a Morphism X->Y"
    implication: str         # E.g., "Must preserve structure..."
    score: float = 1.0       # Confidence score

class CategoricalRouter:
    """
    Routes prompts to their Theoretical Equivalents.
    """
    def __init__(self, lexicon_path: Optional[Path] = None):
        self.mappings: List[Tuple[str, str, str]] = []
        if lexicon_path:
            self._load_lexicon(lexicon_path)
    
    def _load_lexicon(self, path: Path):
        """Parses the invariant_lexicon.md file."""
        if not path.exists():
            return
            
        content = path.read_text(encoding="utf-8")
        # Extract table rows: | English | Theory | Implication |
        # Regex: \|([^|]+)\|([^|]+)\|([^|]+)\|
        matches = re.findall(r"\|([^|]+)\|([^|]+)\|([^|]+)\|", content)
        
        for m in matches:
            english = m[0].strip().strip('"')
            theory = m[1].strip().strip('"')
            implication = m[2].strip()
            if "Plain English" in english: continue # Skip header
            if ":---" in english: continue # Skip separator
            self.mappings.append((english, theory, implication))
            
    def route(self, prompt: str) -> Optional[CategoricalSignature]:
        """
        Routes a user prompt to a CategoricalSignature.
        Currently uses basic keyword heuristic.
        Future: Use vector embeddings (SBE).
        """
        prompt_lower = prompt.lower()
        
        best_match = None
        best_score = 0.0
        
        for english, theory, implication in self.mappings:
            # Simple keyword overlap score
            # "Convert X to Y" -> keywords ["convert", "to"]
            keywords = [k.lower() for k in english.split() if len(k) > 3]
            if not keywords: continue
            
            matches = sum(1 for k in keywords if k in prompt_lower)
            score = matches / len(keywords)
            
            # Debugging print (temporary)
            if matches == 0:
                 print(f"FAILED CHECK '{english}': keywords={keywords}, prompt_lower='{prompt_lower}'")
            print(f"Checking '{english}': keywords={keywords}, matches={matches}, score={score}")
            
            if score > best_score and score > 0.3: # Threshold
                best_score = score
                best_match = CategoricalSignature(english, theory, implication, score)
                
        return best_match

# Singleton Helper
def get_router() -> CategoricalRouter:
    # Locate the lexicon relative to this file? 
    # Or assume standard path.
    # standard path: anomalon_kernel/domain/invariants/invariant_lexicon.md
    current = Path(__file__)
    # machinery/router/categorical_router.py -> .../anomalon_kernel
    kernel_root = current.parent.parent.parent 
    lexicon_path = kernel_root / "domain" / "invariants" / "invariant_lexicon.md"
    return CategoricalRouter(lexicon_path)

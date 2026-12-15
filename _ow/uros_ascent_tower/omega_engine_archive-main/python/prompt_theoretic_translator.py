"""
--- yaml
title: prompt_theoretic_translator
file_name: prompt_theoretic_translator.py
file_location: ~/anomalon/anomalon_kernel/omega_py/prompt_theoretic_translator.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
description: >
  Natural-language prompt -> Categorical & Field-Theoretic Specification.
  Reads a file containing a Plain English prompt and writes a new file with the same
  intent expressed in the Universal Reasoning Kernel (URK) language: Omega-INTERVENTION
  template + lexicon mapping (Plain English -> Morphism / Hamiltonian / Cohomology etc.).
  Use: Minimize ambiguity entropy; treat instructions as mathematical constraints.
---
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Optional

# ---------------------------------------------------------------------------
# Lexicon: Plain English → Theoretic (Source: Category-Theorize strategy)
# ---------------------------------------------------------------------------

PLAIN_TO_THEORETIC: list[tuple[str, str]] = [
    # Order matters: longer phrases first to avoid partial replacement
    (r"\bConvert\s+(.+?)\s+to\s+(.+?)\b", r"Construct a Morphism \1 → \2"),
    (r"\bMake sure it works\b", "Verify the Commutative Diagram"),
    (r"\bDon't break anything\b", "Preserve the Invariants (Noether Limit)"),
    (r"\bCheck for bugs\b", "Calculate the Cohomology (H¹)"),
    (r"\bOptimize this code\b", "Minimize the Action (S)"),
    (r"\bConnect these modules\b", "Define the Tensor Product (⊗)"),
    (r"\bSummarize this\b", "Compute the Colimit (Fusion)"),
    (r"\bFind the specific data\b", "Extract the Local Section"),
    (r"\bensure\s+it\s+works\b", "Verify the Commutative Diagram"),
    (r"\bdo not break\b", "Preserve the Invariants (Noether Limit)"),
    (r"\boptimize\b", "Minimize the Action (S)"),
    (r"\bconnect\s+(?:these\s+)?modules\b", "Define the Tensor Product (⊗)"),
    (r"\bsummarize\b", "Compute the Colimit (Fusion)"),
    (r"\bfind\s+(?:the\s+)?(?:specific\s+)?data\b", "Extract the Local Section"),
]


def _apply_lexicon(text: str) -> str:
    """Replace plain-English phrases with theoretic equivalents (case-insensitive)."""
    out = text
    for pattern, replacement in PLAIN_TO_THEORETIC:
        out = re.sub(pattern, replacement, out, flags=re.IGNORECASE)
    return out


# ---------------------------------------------------------------------------
# Ω-INTERVENTION template (Source: Theoretic Prompt Anatomy)
# ---------------------------------------------------------------------------

def _build_omega_intervention(
    body_theoretic: str,
    *,
    morphism_name: str = "UserSpecifiedMorphism",
    topological_status: str = "Coherent",
    logic_system: str = "Category Theory",
    domain_category: Optional[str] = None,
    codomain_category: Optional[str] = None,
    functor_description: Optional[str] = None,
    adjunction_description: Optional[str] = None,
    hamiltonian: Optional[str] = None,
    symmetry: Optional[str] = None,
    boundary_conditions: Optional[str] = None,
    obstruction_note: Optional[str] = None,
) -> str:
    domain = domain_category or "InputSpace"
    codomain = codomain_category or "OutputSpace"
    functor = functor_description or f"Faithful functor mapping objects in {domain} to {codomain} while preserving structure."
    adj = adjunction_description or "Not specified (optional for reversible/optimal transformations)."
    ham = hamiltonian or "e.g. Minimize Kolmogorov Complexity, Minimize Token Spend."
    sym = symmetry or "e.g. Conservation of Information, Noether: Type Safety."
    bdry = boundary_conditions or "e.g. Must pass ast.parse, No external API calls."
    obst = obstruction_note or "e.g. Circular Dependencies, Magic Gaps (data without provenance)."

    return f"""### Ω-INTERVENTION: {morphism_name}
**Topological Status:** {topological_status}
**Logic System:** {logic_system}

#### 1. The Categorical Signature (The "What")
*   **Domain Category ($\\mathcal{{C}}$):** {domain}
*   **Codomain Category ($\\mathcal{{D}}$):** {codomain}
*   **Functor ($F: \\mathcal{{C}} \\to \\mathcal{{D}}$):** {functor}
*   **Adjunction ($\\dashv$):** {adj}

#### 2. The Physical Constraints (The "How")
*   **Hamiltonian ($H$):** {ham}
*   **Symmetry ($G$):** {sym}
*   **Boundary Conditions ($\\partial M$):** {bdry}

#### 3. The Anomaly Check (The "Why")
*   **Obstruction ($H^1 \\neq 0$):** {obst}

---

#### 4. Translated Instruction (Lexicon-Applied)
The following is the original intent expressed in URK language:

{body_theoretic}
"""


# ---------------------------------------------------------------------------
# Public API: file in → file out
# ---------------------------------------------------------------------------

def translate_prompt_file_to_theoretic(
    input_path: str | Path,
    output_path: str | Path,
    *,
    morphism_name: Optional[str] = None,
    topological_status: str = "Coherent",
    logic_system: str = "Category Theory",
    domain_category: Optional[str] = None,
    codomain_category: Optional[str] = None,
    functor_description: Optional[str] = None,
    hamiltonian: Optional[str] = None,
    symmetry: Optional[str] = None,
    boundary_conditions: Optional[str] = None,
    obstruction_note: Optional[str] = None,
    adjunction_description: Optional[str] = None,
    wrap_in_template: bool = True,
    encoding: str = "utf-8",
) -> str:
    """
    Read a natural-language prompt from a file and write a theoretic prompt to a new file.

    The input file is read as text. Its content is run through the Plain English → Theoretic
    lexicon. If wrap_in_template is True (default), the result is embedded in the
    Ω-INTERVENTION template (Categorical Signature, Physical Constraints, Anomaly Check).
    The result is written to output_path.

    Parameters
    ----------
    input_path : path to the source prompt file (plain English).
    output_path : path where the theoretic prompt will be written.
    morphism_name : optional name for the Ω-INTERVENTION morphism (default from first line).
    topological_status : Coherent | Torn | Open.
    logic_system : Category Theory | Topos Theory | CFT.
    domain_category, codomain_category : input/output spaces for the functor.
    functor_description, adjunction_description : override template text.
    hamiltonian, symmetry, boundary_conditions, obstruction_note : constraint text.
    wrap_in_template : if False, only lexicon-translated body is written.
    encoding : file read/write encoding.

    Returns
    -------
    The full content written to output_path (for inspection or logging).
    """
    path_in = Path(input_path)
    path_out = Path(output_path)

    raw = path_in.read_text(encoding=encoding)
    body_theoretic = _apply_lexicon(raw.strip())

    if not wrap_in_template:
        path_out.write_text(body_theoretic, encoding=encoding)
        return body_theoretic

    # Infer morphism name from first non-empty line if not given
    first_line = raw.strip().split("\n")[0].strip() if raw.strip() else "UserSpecifiedMorphism"
    if morphism_name is None:
        morphism_name = first_line[:60] if first_line else "UserSpecifiedMorphism"

    out_content = _build_omega_intervention(
        body_theoretic,
        morphism_name=morphism_name,
        topological_status=topological_status,
        logic_system=logic_system,
        domain_category=domain_category,
        codomain_category=codomain_category,
        functor_description=functor_description,
        adjunction_description=adjunction_description,
        hamiltonian=hamiltonian,
        symmetry=symmetry,
        boundary_conditions=boundary_conditions,
        obstruction_note=obstruction_note,
    )

    path_out.parent.mkdir(parents=True, exist_ok=True)
    path_out.write_text(out_content, encoding=encoding)
    return out_content


# ---------------------------------------------------------------------------
# CLI: python -m anomalon_kernel.omega_py.prompt_theoretic_translator <input> <output>
# ---------------------------------------------------------------------------

if __name__ == "__main__":
    import sys

    if len(sys.argv) < 3:
        print(
            "Usage: python -m anomalon_kernel.omega_py.prompt_theoretic_translator <input_file> <output_file>",
            file=sys.stderr,
        )
        sys.exit(1)
    in_path = sys.argv[1]
    out_path = sys.argv[2]
    translate_prompt_file_to_theoretic(in_path, out_path)
    print(f"Theoretic prompt written to {out_path}")

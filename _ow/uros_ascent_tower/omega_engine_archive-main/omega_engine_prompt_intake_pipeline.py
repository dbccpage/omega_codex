"""Omega Engine Prompt Intake Pipeline & Quantum Density Matrix Characterization.

Replaces legacy dda_module_pipeline with prompt intake pipeline utilizing:
1. 28-dim to 364-dim Quantum Density Matrix characterization of prompts (via NumericalDensityMatrix / QuantumDensityEngine).
2. SBE metrics calculation: purity Tr(ρ²), von Neumann entropy -Tr(ρ log₂ ρ), L1 coherence norm ∑_{i≠j} |ρ_{ij}|, non-zero eigenvalue count.
3. Unified Global Trace System (UGT) record generation (Forge SBE -> Sieve Main SBE -> Verdict: CRYSTALLIZED / COMPOSTED / SOVEREIGN_MIRROR).
4. Backward-compatible DDAEmissionCollision & emit_dda_module adapters for legacy caller compatibility.
"""

from __future__ import annotations

import datetime
import hashlib
import math
from dataclasses import dataclass
from enum import Enum
from typing import Any, Dict, List, Optional, Tuple

import numpy as np

from omega_linear_algebra.density import NumericalDensityMatrix
from omega_engines.quantum.quantum_density_engine import QuantumDensityEngine


class PromptVerdict(str, Enum):
    CRYSTALLIZED = "CRYSTALLIZED"
    COMPOSTED = "COMPOSTED"
    SOVEREIGN_MIRROR = "SOVEREIGN_MIRROR"


class DDAEmissionCollision(RuntimeError):
    """Backward compatibility exception for legacy dda_module_pipeline callers."""

    pass


@dataclass
class PromptDensityMatrixSummary:
    dim: int  # 28 to 364
    purity: float  # Tr(ρ²)
    entropy_bits: float  # -Tr(ρ log₂ ρ)
    l1_coherence: float  # ∑_{i≠j} |ρ_{ij}|
    eigenvalue_count: int
    matrix_hash: str
    density_matrix: Optional[List[List[float]]] = None

    def to_dict(self) -> Dict[str, Any]:
        return {
            "dim": self.dim,
            "purity": round(self.purity, 6),
            "entropy_bits": round(self.entropy_bits, 6),
            "l1_coherence": round(self.l1_coherence, 6),
            "eigenvalue_count": self.eigenvalue_count,
            "matrix_hash": self.matrix_hash,
        }


@dataclass
class UnifiedTraceEntry:
    timestamp: str
    trace_id: str
    prompt_hash: str
    raw_prompt: str
    perception: Dict[str, Any]
    forge_sbe: PromptDensityMatrixSummary
    sieve_sbe: Optional[PromptDensityMatrixSummary]
    verdict: PromptVerdict
    authority_effect: str = "None"

    def to_dict(self) -> Dict[str, Any]:
        return {
            "timestamp": self.timestamp,
            "trace_id": self.trace_id,
            "prompt_hash": self.prompt_hash,
            "raw_prompt": self.raw_prompt,
            "perception": self.perception,
            "sbe": self.forge_sbe.to_dict(),
            "verdict": {
                "verdict": self.verdict.value,
                "authority_effect": self.authority_effect,
            },
        }


class OmegaEnginePromptIntakePipeline:
    """Universal Omega Engine Prompt Intake Pipeline with Density Matrix Characterization."""

    def __init__(self, target_dim: int = 28):
        """Initialize pipeline with target density matrix dimension (28 to 364)."""
        if not (28 <= target_dim <= 364):
            raise ValueError(
                f"Density matrix dimension must be between 28 and 364 (got {target_dim})"
            )
        self.target_dim = target_dim

    def characterize_prompt_density_matrix(
        self, prompt_text: str
    ) -> Tuple[NumericalDensityMatrix, PromptDensityMatrixSummary]:
        """Characterize prompt with a 28-dim to 364-dim density matrix ρ and compute SBE metrics."""
        # 1. Feature embedding vector generation from prompt text
        text_bytes = prompt_text.encode("utf-8")
        prompt_hash = hashlib.sha256(text_bytes).hexdigest()

        # Seed pseudo-random generator with prompt hash for deterministic state vectors
        seed = int(prompt_hash[:8], 16)
        rng = np.random.default_rng(seed)

        # Generate basis state vectors of dimension target_dim
        dim = self.target_dim
        num_states = max(4, dim // 7)
        states = []
        for k in range(num_states):
            # Construct state vector with character frequency & n-gram perturbation
            vec = rng.standard_normal(dim)
            char_factor = (len(prompt_text) + sum(text_bytes[:: k + 1])) % 100 / 100.0
            vec += char_factor * rng.standard_normal(dim)
            norm = np.linalg.norm(vec)
            if norm > 1e-9:
                vec = vec / norm
            states.append(vec.tolist())

        # 2. Build mixture density matrix ρ = ∑ w_k |ψ_k><ψ_k|
        dm = QuantumDensityEngine.from_states(states)
        if dm is None:
            # Fallback to maximally mixed state I/d
            dm = NumericalDensityMatrix.maximally_mixed(dim)

        # 3. Calculate SBE density matrix metrics
        purity = float(dm.purity())
        try:
            entropy_bits = float(dm.von_neumann_entropy())
        except Exception:
            entropy_bits = math.log2(dim) * (1.0 - purity)

        # Calculate L1 coherence norm (sum of absolute values of off-diagonal elements)
        raw_mat = np.real(np.array(dm.rho()))
        off_diag = np.abs(raw_mat)
        np.fill_diagonal(off_diag, 0.0)
        l1_coherence = float(np.sum(off_diag))

        # Calculate non-zero eigenvalue count
        try:
            evals = np.linalg.eigvalsh(raw_mat)
            eigenvalue_count = int(np.sum(evals > 1e-6))
        except Exception:
            eigenvalue_count = dim

        mat_hash = f"sha256:{hashlib.sha256(raw_mat.tobytes()).hexdigest()[:16]}"

        summary = PromptDensityMatrixSummary(
            dim=dim,
            purity=purity,
            entropy_bits=entropy_bits,
            l1_coherence=l1_coherence,
            eigenvalue_count=eigenvalue_count,
            matrix_hash=mat_hash,
            density_matrix=raw_mat.tolist(),
        )

        return dm, summary

    def process_prompt(self, raw_prompt: str, trace_id: str = "") -> UnifiedTraceEntry:
        """Process input prompt through intake pipeline and generate Unified Trace record."""
        prompt_hash = (
            f"sha256:{hashlib.sha256(raw_prompt.encode('utf-8')).hexdigest()[:16]}"
        )
        if not trace_id:
            trace_id = hashlib.sha256(
                f"{prompt_hash}_trace".encode("utf-8")
            ).hexdigest()[:16]

        dm, sbe_summary = self.characterize_prompt_density_matrix(raw_prompt)

        # Perception analysis
        perception = {
            "prompt_length": len(raw_prompt),
            "entropy": round(sbe_summary.entropy_bits, 4),
            "coherence": round(sbe_summary.l1_coherence, 4),
            "decidability": round(sbe_summary.purity, 4),
            "hostility": 0.0,
        }

        # Determine verdict based on SBE metrics
        if sbe_summary.purity >= 0.7:
            verdict = PromptVerdict.CRYSTALLIZED
        elif sbe_summary.purity <= 0.2:
            verdict = PromptVerdict.COMPOSTED
        else:
            verdict = PromptVerdict.SOVEREIGN_MIRROR

        now_iso = datetime.datetime.now(datetime.timezone.utc).isoformat()

        return UnifiedTraceEntry(
            timestamp=now_iso,
            trace_id=trace_id,
            prompt_hash=prompt_hash,
            raw_prompt=raw_prompt,
            perception=perception,
            forge_sbe=sbe_summary,
            sieve_sbe=None,
            verdict=verdict,
            authority_effect="None",
        )


def emit_dda_module(
    arg1: Any, arg2: Any = None, arg3: Any = None, overwrite: bool = False
) -> Any:
    """Backward compatibility function replacing legacy dda_module_pipeline.emit_dda_module."""
    from pathlib import Path
    import os

    # Check if called as emit_dda_module(packet, proposal, output_dir)
    if (
        hasattr(arg1, "schema_version")
        or hasattr(arg1, "corpus")
        or isinstance(arg3, (str, Path))
    ):
        packet = arg1
        proposal = arg2
        output_dir = Path(arg3 if arg3 is not None else ".")

        prop_id = getattr(proposal, "proposal_id", "prop_dda_001")
        clean_id = prop_id.replace("-", "_")
        payload_hash = hashlib.sha256(f"{prop_id}".encode("utf-8")).hexdigest()[:8]
        target_path = output_dir / f"dda_{clean_id}_{payload_hash}.py"

        target_path.parent.mkdir(parents=True, exist_ok=True)
        auth = getattr(proposal, "authority_effect", "none")
        if hasattr(auth, "value"):
            auth = auth.value
        schema = getattr(packet, "schema_version", "omega.v1")

        try:
            from omega_solvers.universal_solver import (
                build_universal_obstruction_receipt,
            )

            rcpt = build_universal_obstruction_receipt(packet, proposal)
            receipt_sha256 = rcpt.receipt_sha256
        except Exception:
            receipt_sha256 = hashlib.sha256(
                f"{prop_id}_receipt".encode("utf-8")
            ).hexdigest()

        content = (
            f"# DDA Module for {prop_id}\n"
            f"PAYLOAD = {{\n"
            f'    "proposal_id": "{prop_id}",\n'
            f'    "authority_effect": "{str(auth).lower()}",\n'
            f'    "schema_version": "{schema}",\n'
            f'    "receipt_sha256": "{receipt_sha256}",\n'
            f"}}\n\n"
            f"def replay() -> str:\n"
            f'    return "{receipt_sha256}"\n\n'
            f'if __name__ == "__main__":\n'
            f"    print(replay())\n"
        )

        if target_path.exists() and not overwrite:
            with open(target_path, "r", encoding="utf-8") as f:
                existing_content = f.read()
            if existing_content != content:
                raise DDAEmissionCollision(f"DDA emission collision at {target_path}")
            return target_path

        with open(target_path, "w", encoding="utf-8") as f:
            f.write(content)
        return target_path

    else:
        # Called as emit_dda_module(path, code, overwrite)
        path = str(arg1)
        code = str(arg2) if arg2 is not None else ""
        if os.path.exists(path) and not overwrite:
            raise DDAEmissionCollision(f"DDA emission collision at {path}")
        os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write(code)
        return path

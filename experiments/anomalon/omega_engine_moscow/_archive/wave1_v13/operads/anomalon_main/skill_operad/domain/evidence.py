from __future__ import annotations

"""Evidence, Residuals, and Diagnostic Observations for Coloured Operads.

Single Residual monoid for the package. Accepts both the obligations/risk API
and the legacy claims/unverified/risk_score API so facades need no translation.

AuthorityEffect: None.
"""
import hashlib
import json
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, Optional, Sequence, Tuple
from .witness import Witness
from .concrete_witness import ConcreteWitness
from .hallucination_witness import HallucinationWitness
from .path_obstruction_witness import PathObstructionWitness
from .residual import Residual
from .evidence_empty_binding import EMPTY
from .command_record import CommandRecord
from .evidence_receipt import EvidenceReceipt
from .diagnostic_observation import DiagnosticObservation

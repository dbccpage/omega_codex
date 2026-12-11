from __future__ import annotations

"""Fail-closed classification for legacy operad residual observations.

Rows in ``evidence_trace.json`` are useful diagnostics, but neither the legacy
shape nor the current content-addressed recorder binds an artifact, executable,
metric, environment, and independent verifier.  Consequently no row parsed by
this compatibility module can certify contraction, equivalence, or promotion.

AuthorityEffect: None.
"""
from dataclasses import dataclass
import math
from typing import Any, Mapping
from .evidence_observations_support import RECORDED_SCHEMA
from .residual_observation_error import ResidualObservationError
from .residual_observation import ResidualObservation
from .legacy_residual_observation import LegacyResidualObservation
from .recorded_residual_observation import RecordedResidualObservation
from .evidence_observations_support import classify_residual_observation
from .evidence_observations_support import classify_residual_rows

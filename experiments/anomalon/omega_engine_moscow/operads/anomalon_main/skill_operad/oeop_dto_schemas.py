from __future__ import annotations

"""OEOP DTO schema models; existing WAS wire names and schemas are retained.

AuthorityEffect: None.
"""
from typing import List, Literal, Optional
from pydantic import BaseModel, ConfigDict, Field, model_validator
from .wasdto import WASDTO
from .was_role_profile import WASRoleProfile
from .was_role_plan_dto import WASRolePlanDTO
from .was_lifecycle_plan_dto import WASLifecyclePlanDTO
from .was_provider_spec import WASProviderSpec
from .was_provider_observation_dto import WASProviderObservationDTO

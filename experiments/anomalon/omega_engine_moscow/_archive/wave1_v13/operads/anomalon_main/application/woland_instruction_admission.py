from __future__ import annotations

"Independent, signed governance decision for one exact Woland selection.\n\nAn OEWAS source document, candidate plan, or manifest field cannot approve\nitself. The trusted SSH signer list is supplied outside the manifest. This\nmodule verifies a decision; it does not dispatch Woland or alter OEEIS guard\nadmission. AuthorityEffect: None.\n"
import hashlib
import json
import re
from dataclasses import dataclass
from pathlib import Path
from .woland_task_selection import SelectedCandidatePlanV01, WolandTaskShapeV01, task_shape_digest
from .woland_instruction_admission_support import SCHEMA
from .woland_instruction_admission_support import SIGNATURE_NAMESPACE
from .woland_instruction_admission_support import _DIGEST
from .woland_instruction_admission_support import _IDENTITY
from .woland_instruction_admission_support import _MAX_MANIFEST_BYTES
from .woland_instruction_admission_support import _MAX_SIGNATURE_BYTES
from .woland_instruction_admission_support import _FIELDS
from .instruction_admission_refusal import InstructionAdmissionRefusal
from .woland_instruction_admission_support import _canonical
from .woland_instruction_admission_support import source_snapshot_digest
from .woland_instruction_admission_support import ordered_bodies_digest
from .verified_instruction_admission_v01 import VerifiedInstructionAdmissionV01
from .woland_instruction_admission_support import instruction_plan_transport
from .woland_instruction_admission_support import verify_signed_instruction_admission
from .woland_instruction_admission_support import _EXPORTS as __all__

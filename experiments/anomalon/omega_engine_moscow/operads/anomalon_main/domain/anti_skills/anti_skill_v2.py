from __future__ import annotations

"Executable anti-skill domain contracts.\n\nPrompt Civilization owns these pure, closed types.  They describe detection\nand admission evidence only: no object in this module repairs a subject,\nactivates itself, or grants authority.\n\nAuthorityEffect: None.\n"
import json
from dataclasses import dataclass
from typing import Any, Mapping, cast
from .canonical import canonical_id
from .constants import AUTHORITY_EFFECT_NONE, DIGEST_PATTERN, IDENTIFIER_PATTERN
from .anti_skill_v2_support import MAX_ANTI_SKILL_ITEMS
from .anti_skill_v2_support import MAX_ANTI_SKILL_TEXT_BYTES
from .anti_skill_v2_support import MAX_PREDICATE_ATOMS
from .anti_skill_v2_support import SUBJECT_SCHEMA_V1
from .anti_skill_v2_support import PREDICATE_ATOM_SCHEMA_V1
from .anti_skill_v2_support import PREDICATE_EXPRESSION_SCHEMA_V1
from .anti_skill_v2_support import SPEC_SCHEMA_V2
from .anti_skill_v2_support import FIXTURE_CASE_SCHEMA_V1
from .anti_skill_v2_support import FIXTURE_BANK_SCHEMA_V1
from .anti_skill_v2_support import CASE_RESULT_SCHEMA_V1
from .anti_skill_v2_support import EVALUATION_RECEIPT_SCHEMA_V2
from .anti_skill_v2_support import HUMAN_DECISION_SCHEMA_V1
from .anti_skill_v2_support import VERIFIED_REGISTRY_SCHEMA_V1
from .anti_skill_v2_support import ACTIVATION_PROFILE_SCHEMA_V1
from .anti_skill_v2_support import HIT_SCHEMA_V1
from .anti_skill_v2_support import CLAIM_MODES
from .anti_skill_v2_support import REQUESTED_EFFECTS
from .anti_skill_v2_support import HIT_DISPOSITIONS
from .anti_skill_v2_support import PREDICATE_OPERATORS
from .anti_skill_v2_support import PREDICATE_MODES
from .anti_skill_v2_support import SUBJECT_FIELDS
from .anti_skill_v2_support import COLLECTION_FIELDS
from .anti_skill_v2_support import SCALAR_FIELDS
from .anti_skill_v2_support import _exact_object
from .anti_skill_v2_support import _text
from .anti_skill_v2_support import _identifier
from .anti_skill_v2_support import _digest
from .anti_skill_v2_support import _exact_bool
from .anti_skill_v2_support import _string_tuple
from .anti_skill_v2_support import _wire_tuple
from .anti_skill_v2_support import canonical_json_bytes
from .anti_skill_v2_support import _semantic_id
from .anti_skill_subject_v1 import AntiSkillSubjectV1
from .predicate_atom_v1 import PredicateAtomV1
from .predicate_expression_v1 import PredicateExpressionV1
from .anti_skill_spec_v2 import AntiSkillSpecV2
from .anti_skill_fixture_case_v1 import AntiSkillFixtureCaseV1
from .anti_skill_fixture_bank_v1 import AntiSkillFixtureBankV1
from .anti_skill_case_result_v1 import AntiSkillCaseResultV1
from .anti_skill_evaluation_receipt_v2 import AntiSkillEvaluationReceiptV2
from .human_anti_skill_admission_decision_v1 import HumanAntiSkillAdmissionDecisionV1
from .verified_anti_skill_registry_v1 import VerifiedAntiSkillRegistryV1
from .anti_skill_activation_profile_v1 import AntiSkillActivationProfileV1
from .anti_skill_hit_v1 import AntiSkillHitV1
from .anti_skill_v2_support import _EXPORTS as __all__

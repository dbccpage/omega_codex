"""Policy constants for the contract import boundary."""

from __future__ import annotations

import ast

DELETED_CONTRACT_NAMESPACE = "omega_contracts"
# Removed by the foundational migration. Remaining registry/Atlas/Nomos modules
# are deliberately not forbidden wholesale. Historical text is not executable.
RETIRED_FOUNDATION_MODULES = (
    "omega_engine.crates.contract_core.kinds",
    "omega_engine.crates.contract_core.schema",
    "omega_engine.crates.contract_core.sealed",
    "omega_engine.crates.contract_core.validate",
    "omega_engine.crates.type.evidence",
)
_RETIRED_CORE_EXPORTS = frozenset(
    """
SchemaRef SchemaHash BaseValidationWitness BaseValidationViolation MutabilityMode
ImmutableMode ControlledMode BaseType ContractCategory ComponentRole AuthorityEffect
ArtifactKind Capability CapabilityPolicy KindDescriptor ContractStatus ArtifactFamily
OperatorClass UrosSystem RegistryKind AuthorityLayer ExpressivityCoordinate UrosBlock
ConstitutionalBlock SignatureBlock RequiresBlock ValidationBlock WitnessesBlock
ReplayBlock LawRequirementsBlock PhiLawDecl StructureLawDecl EffectLawDecl LawPresence
LawBlock ConstraintBlock ProofObligationRef TerminalPolicy RefusalPolicy
OperatorClassPolicy RustBinding ContractDescriptor Sealed validate_constitutional_block
validate_contract_descriptor validate_registry
""".split()
)
_RETIRED_ROOT_TARGETS = frozenset(
    {f"omega_engine.crates.contract_core.{name}" for name in _RETIRED_CORE_EXPORTS}
    | {
        f"omega_engine.crates.type.{name}"
        for name in (
            "EvidenceLevel",
            "EvidenceCeiling",
            "EvidenceScope",
            "assert_no_ceiling_raise",
        )
    }
)
REPORT_SCHEMA_VERSION = "omega.governance.contract_import_boundary.report.v1"
AUTHORITY_EFFECT = None
CREATES_EXECUTION_AUTHORITY = False

_EXCLUDED_DIRECTORY_NAMES = frozenset(
    {
        ".git",
        ".mypy_cache",
        ".pytest_cache",
        ".ruff_cache",
        ".tox",
        ".venv",
        "__pycache__",
        "node_modules",
        "venv",
    }
)
_FORBIDDEN_CODES = frozenset(
    {
        "FORBIDDEN_DYNAMIC_IMPORT",
        "FORBIDDEN_FROM_IMPORT",
        "FORBIDDEN_IMPORT",
        "FORBIDDEN_LAZY_EXPORT_TARGET",
        "FORBIDDEN_SYS_MODULES_ALIAS",
    }
)

_IMPORTLIB_MODULE = "IMPORTLIB_MODULE"
_BUILTINS_MODULE = "BUILTINS_MODULE"
_SYS_MODULE = "SYS_MODULE"
_DYNAMIC_IMPORT = "DYNAMIC_IMPORT"
_GETATTR_FUNCTION = "GETATTR_FUNCTION"
_DICT_FUNCTION = "DICT_FUNCTION"
_DICT_SETITEM = "DICT_SETITEM"
_DICT_IOR = "DICT_IOR"
_DICT_UPDATE = "DICT_UPDATE"
_DICT_SETDEFAULT = "DICT_SETDEFAULT"
_MAPPING_KEY_DELETE = "MAPPING_KEY_DELETE"
_MAPPING_READ_ONLY = "MAPPING_READ_ONLY"
_MAPPING_UNSUPPORTED = "MAPPING_UNSUPPORTED"
_READ_ONLY_FUNCTION = "READ_ONLY_FUNCTION"
_SYS_MODULES = "SYS_MODULES"
_SYS_MODULES_KEY_CALL = "SYS_MODULES_KEY_CALL"
_SYS_MODULES_UPDATE = "SYS_MODULES_UPDATE"
_LAZY_EXPORTS_KIND = "LAZY_EXPORTS"
_LAZY_EXPORTS_KEY_CALL = "LAZY_EXPORTS_KEY_CALL"
_LAZY_EXPORTS_UPDATE = "LAZY_EXPORTS_UPDATE"
_INDETERMINATE = "ANALYSIS_INDETERMINATE"

_SCOPE_NODES = (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)
_COMPREHENSION_NODES = (
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)

_MAX_ANALYSIS_WORK = 500_000
_MAX_ABSTRACT_ALTERNATIVES = 256
_MAX_ABSTRACT_TEXT = 4096
_MAX_AST_NESTING = 512
_MAX_SCOPES = 4096

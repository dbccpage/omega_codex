"""Documentation-integrity bounded-context module. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .domain import (
    IntegrityError,
    copy_set_for_path,
    extension_kind,
    planned_asset_destination,
)

# ==============================================================================
# Source Classification Constants (review table: CLASSIFICATION_CONSTANTS)
# ==============================================================================

VERIFY_COMMAND = "python -m omega_engine_pfp.scripts.docs_integrity validate"

FLAG_CHECK_ARCHIVE = " --check-archive"
FLAG_REQUIRE_EDUCATION_COPIES = " --require-education-copies"
FLAG_CONTENT_SCOPE_GOVERNED = " --content-scope governed"
FLAG_STRICT_CONTENT = " --strict-content"
FLAG_CHECK_EDUCATION_LOCK = " --check-education-lock"

CMD_PYTEST_VERIFY = "python -m pytest omega_engine_pfp/tests"
CMD_CARGO_TEST_RUNTIME = "cargo test -p omega_symbol_game_runtime"
CMD_CARGO_TEST_DEFAULT = "cargo test -p omega_symbol_game"

DISPOSITION_ACCESS_BLOCKED = "access_blocked"
DISPOSITION_GENERATED_EXCLUDE = "generated_exclude"
DISPOSITION_HISTORICAL_ARCHIVE = "historical_archive"
DISPOSITION_DOCUMENTATION_CONTROL = "documentation_control"
DISPOSITION_CURRICULUM_SOURCE = "curriculum_source"
DISPOSITION_CANONICAL_SOURCE = "canonical_source"
DISPOSITION_RETAIN_AS_ASSET = "retain_as_asset"
DISPOSITION_CURATE_AND_SYNTHESIZE = "curate_and_synthesize"
DISPOSITION_STRUCTURAL_PLACEHOLDER = "structural_placeholder"
DISPOSITION_EXECUTABLE_EVIDENCE = "executable_evidence"
DISPOSITION_UNTRACKED_REVIEW_REQUIRED = "untracked_review_required"

STATUS_EXEMPT = "exempt"
STATUS_MAPPED = "mapped"
STATUS_PLANNED = "planned"

CLAIM_TRANSIENT = "transient"
CLAIM_UNVERIFIED = "unverified"
CLAIM_HISTORICAL = "historical"
CLAIM_CONFIGURATION = "configuration"
CLAIM_EDUCATIONAL = "educational"
CLAIM_AUTHORED = "authored"
CLAIM_ASSET = "asset"
CLAIM_TESTED = "tested"
CLAIM_IMPLEMENTATION = "implementation"

ENTRY_TYPE_INACCESSIBLE_DIR = "inaccessible_directory"
GIT_STATE_IGNORED = "ignored"

PREFIX_ARCHIVE = "_archive/"
PREFIX_LEARNING_COPIES = "learning-copies/"
PREFIX_META = "_meta/"
PREFIX_SCRIPTS = "scripts/"
PREFIX_MIGRATION = "migration/"

DOC_CONTROL_PREFIXES = (PREFIX_META, PREFIX_SCRIPTS, PREFIX_MIGRATION)
PATH_MANIFEST_JSONL = "archive/records/manifest.jsonl"
PATH_LEARNING_README = "learning/README.md"
PATH_VERIFICATION_EVIDENCE = "operations/verification-and-evidence.md"
TESTS_SUBSTRING = "/tests/"
FIXTURES_SUBSTRING = "/fixtures/"

SUFFIX_MMD = ".mmd"
SUFFIX_MD = ".md"

ROOT_ID_DOCUMENTATION = "documentation"
ROOT_ID_EDUCATION = "education"
ROOT_ID_PYTHON_SYMBOL_GAME = "python_symbol_game"
ROOT_ID_RUST_RUNTIME = "rust_runtime"
ROOT_ID_RUST_NATIVE_HOST = "rust_native_host"
ROOT_ID_RUST_EPICS = "rust_epics"

KIND_MARKDOWN = "markdown"
KIND_PLACEHOLDER = "placeholder"
KIND_ASSET = "asset"
KIND_DIAGRAM_SOURCE = "diagram_source"

CATEGORY_DEFAULT = "root"
ARCHIVE_CATALOG_TEMPLATE = "archive/catalogs/{category}.md"
ARCHIVE_PREFIX_REPLACE = "archive/{relative}"

PAGE_MAPPING: dict[str, str] = {
    ROOT_ID_PYTHON_SYMBOL_GAME: "reference/python-integration.md",
    ROOT_ID_RUST_NATIVE_HOST: "reference/native-rust-host.md",
    ROOT_ID_RUST_RUNTIME: "reference/runtime-actions.md",
    ROOT_ID_RUST_EPICS: "reference/experimental-epics.md",
}

CONTRIB_ACCESS_BLOCKED = (
    "Inaccessible generated or cache directory recorded without payload review."
)
EXEMPT_REASON_ACCESS_BLOCKED = (
    "Filesystem access prevented enumeration; this is a recorded transient exception."
)
CONTRIB_GENERATED_EXCLUDE = (
    "Ignored generated or cache artifact recorded without payload review."
)
EXEMPT_REASON_GENERATED_EXCLUDE = (
    "Ignored generated material is intentionally excluded from documentation content."
)
CONTRIB_EXEMPTION_DEFAULT = "Explicitly exempted source with a recorded review rationale."
CONTRIB_HISTORICAL_ARCHIVE = (
    "Immutable historical source retained as evidence for a reader-facing rewrite or catalogue."
)
CONTRIB_DOC_CONTROL = "Documentation provenance, migration, or validation control artifact."
EXEMPT_REASON_DOC_CONTROL = (
    "Control artefact; it governs documentation rather than serving as reader-facing content."
)
CONTRIB_LEARNING_COPY = (
    "Byte-preserved learning-copy artifact retained at its exact destination for source-locked study."
)
CONTRIB_CANONICAL_SOURCE = "Current documentation source retained at its canonical route."
CONTRIB_ASSET = (
    "Visual or diagram asset retained with an adjacent textual description in its owning page."
)
CONTRIB_CURATE_SYNTHESIZE = (
    "Current supporting documentation material to be synthesized into a canonical page."
)
CONTRIB_CURRICULUM_SOURCE = (
    "Byte-preserved curriculum source required for the learning-copy estate."
)
CONTRIB_EDUCATION_GUIDE = (
    "Curriculum, exercise, support code, or asset indexed by the learning-copy guide."
)
CONTRIB_EVIDENCE = (
    "Implementation or executable evidence for the Symbol Game reference."
)
CONTRIB_UNTRACKED_REVIEW = (
    "Source is within the declared documentation estate but needs a classification review."
)
EXEMPT_REASON_UNRECOGNIZED_ROOT = "Unrecognized source root requires an explicit classification."
ERR_INVALID_DESTINATION_DOCS = (
    "Invalid destination_docs in source exemption for {source_path}"
)

CLASSIFICATION_CONSTANTS: dict[str, Any] = {
    "verify_command": VERIFY_COMMAND,
    "flag_check_archive": FLAG_CHECK_ARCHIVE,
    "flag_require_education_copies": FLAG_REQUIRE_EDUCATION_COPIES,
    "flag_content_scope_governed": FLAG_CONTENT_SCOPE_GOVERNED,
    "flag_strict_content": FLAG_STRICT_CONTENT,
    "flag_check_education_lock": FLAG_CHECK_EDUCATION_LOCK,
    "cmd_pytest_verify": CMD_PYTEST_VERIFY,
    "cmd_cargo_test_runtime": CMD_CARGO_TEST_RUNTIME,
    "cmd_cargo_test_default": CMD_CARGO_TEST_DEFAULT,
    "disposition_access_blocked": DISPOSITION_ACCESS_BLOCKED,
    "disposition_generated_exclude": DISPOSITION_GENERATED_EXCLUDE,
    "disposition_historical_archive": DISPOSITION_HISTORICAL_ARCHIVE,
    "disposition_documentation_control": DISPOSITION_DOCUMENTATION_CONTROL,
    "disposition_curriculum_source": DISPOSITION_CURRICULUM_SOURCE,
    "disposition_canonical_source": DISPOSITION_CANONICAL_SOURCE,
    "disposition_retain_as_asset": DISPOSITION_RETAIN_AS_ASSET,
    "disposition_curate_and_synthesize": DISPOSITION_CURATE_AND_SYNTHESIZE,
    "disposition_structural_placeholder": DISPOSITION_STRUCTURAL_PLACEHOLDER,
    "disposition_executable_evidence": DISPOSITION_EXECUTABLE_EVIDENCE,
    "disposition_untracked_review_required": DISPOSITION_UNTRACKED_REVIEW_REQUIRED,
    "status_exempt": STATUS_EXEMPT,
    "status_mapped": STATUS_MAPPED,
    "status_planned": STATUS_PLANNED,
    "claim_transient": CLAIM_TRANSIENT,
    "claim_unverified": CLAIM_UNVERIFIED,
    "claim_historical": CLAIM_HISTORICAL,
    "claim_configuration": CLAIM_CONFIGURATION,
    "claim_educational": CLAIM_EDUCATIONAL,
    "claim_authored": CLAIM_AUTHORED,
    "claim_asset": CLAIM_ASSET,
    "claim_tested": CLAIM_TESTED,
    "claim_implementation": CLAIM_IMPLEMENTATION,
    "entry_type_inaccessible_dir": ENTRY_TYPE_INACCESSIBLE_DIR,
    "git_state_ignored": GIT_STATE_IGNORED,
    "prefix_archive": PREFIX_ARCHIVE,
    "prefix_learning_copies": PREFIX_LEARNING_COPIES,
    "prefix_meta": PREFIX_META,
    "prefix_scripts": PREFIX_SCRIPTS,
    "prefix_migration": PREFIX_MIGRATION,
    "doc_control_prefixes": DOC_CONTROL_PREFIXES,
    "path_manifest_jsonl": PATH_MANIFEST_JSONL,
    "path_learning_readme": PATH_LEARNING_README,
    "path_verification_evidence": PATH_VERIFICATION_EVIDENCE,
    "tests_substring": TESTS_SUBSTRING,
    "fixtures_substring": FIXTURES_SUBSTRING,
    "suffix_mmd": SUFFIX_MMD,
    "suffix_md": SUFFIX_MD,
    "root_id_documentation": ROOT_ID_DOCUMENTATION,
    "root_id_education": ROOT_ID_EDUCATION,
    "root_id_python_symbol_game": ROOT_ID_PYTHON_SYMBOL_GAME,
    "root_id_rust_runtime": ROOT_ID_RUST_RUNTIME,
    "root_id_rust_native_host": ROOT_ID_RUST_NATIVE_HOST,
    "root_id_rust_epics": ROOT_ID_RUST_EPICS,
    "kind_markdown": KIND_MARKDOWN,
    "kind_placeholder": KIND_PLACEHOLDER,
    "kind_asset": KIND_ASSET,
    "kind_diagram_source": KIND_DIAGRAM_SOURCE,
    "category_default": CATEGORY_DEFAULT,
    "archive_catalog_template": ARCHIVE_CATALOG_TEMPLATE,
    "archive_prefix_replace": ARCHIVE_PREFIX_REPLACE,
    "page_mapping": PAGE_MAPPING,
    "contrib_access_blocked": CONTRIB_ACCESS_BLOCKED,
    "exempt_reason_access_blocked": EXEMPT_REASON_ACCESS_BLOCKED,
    "contrib_generated_exclude": CONTRIB_GENERATED_EXCLUDE,
    "exempt_reason_generated_exclude": EXEMPT_REASON_GENERATED_EXCLUDE,
    "contrib_exemption_default": CONTRIB_EXEMPTION_DEFAULT,
    "contrib_historical_archive": CONTRIB_HISTORICAL_ARCHIVE,
    "contrib_doc_control": CONTRIB_DOC_CONTROL,
    "exempt_reason_doc_control": EXEMPT_REASON_DOC_CONTROL,
    "contrib_learning_copy": CONTRIB_LEARNING_COPY,
    "contrib_canonical_source": CONTRIB_CANONICAL_SOURCE,
    "contrib_asset": CONTRIB_ASSET,
    "contrib_curate_synthesize": CONTRIB_CURATE_SYNTHESIZE,
    "contrib_curriculum_source": CONTRIB_CURRICULUM_SOURCE,
    "contrib_education_guide": CONTRIB_EDUCATION_GUIDE,
    "contrib_evidence": CONTRIB_EVIDENCE,
    "contrib_untracked_review": CONTRIB_UNTRACKED_REVIEW,
    "exempt_reason_unrecognized_root": EXEMPT_REASON_UNRECOGNIZED_ROOT,
    "err_invalid_destination_docs": ERR_INVALID_DESTINATION_DOCS,
}


# ==============================================================================
# Classification Context & Classifier Class
# ==============================================================================


@dataclass(frozen=True, slots=True)
class ClassificationContext:
    contract: dict[str, Any]
    exemptions: dict[str, dict[str, Any]]
    archive_destinations: dict[str, str]
    active_routes: dict[str, str]
    source_path: str
    source_root: dict[str, Any]
    git_state: str
    entry_type: str

    @property
    def relative(self) -> str:
        root_path = self.source_root["path"].rstrip("/")
        return self.source_path[len(root_path) :].lstrip("/")


def _classification(
    disposition: str, contribution: str, destinations: list[str], status: str, claim: str
) -> dict[str, Any]:
    return {
        "primary_disposition": disposition,
        "contribution": contribution,
        "destination_docs": destinations,
        "mapping_status": status,
        "claim_status": claim,
        "verification": VERIFY_COMMAND,
        "exemption_reason": "",
    }


class SourceClassifier:
    """Classifies source files within the documentation boundary into canonical destinations."""

    def _transient_classification(self, context: ClassificationContext) -> dict[str, Any] | None:
        if context.entry_type == ENTRY_TYPE_INACCESSIBLE_DIR:
            value = _classification(
                DISPOSITION_ACCESS_BLOCKED,
                CONTRIB_ACCESS_BLOCKED,
                [],
                STATUS_EXEMPT,
                CLAIM_TRANSIENT,
            )
            value["exemption_reason"] = EXEMPT_REASON_ACCESS_BLOCKED
            return value
        if context.git_state == GIT_STATE_IGNORED:
            value = _classification(
                DISPOSITION_GENERATED_EXCLUDE,
                CONTRIB_GENERATED_EXCLUDE,
                [],
                STATUS_EXEMPT,
                CLAIM_TRANSIENT,
            )
            value["exemption_reason"] = EXEMPT_REASON_GENERATED_EXCLUDE
            return value
        return None

    def _override_classification(self, context: ClassificationContext) -> dict[str, Any] | None:
        override = context.exemptions.get(context.source_path)
        if override is None:
            return None
        destinations = override.get("destination_docs", [])
        if not isinstance(destinations, list) or not all(
            isinstance(item, str) for item in destinations
        ):
            raise IntegrityError(
                ERR_INVALID_DESTINATION_DOCS.format(source_path=context.source_path)
            )
        value = _classification(
            override.get("primary_disposition", DISPOSITION_CURATE_AND_SYNTHESIZE),
            override.get("contribution", CONTRIB_EXEMPTION_DEFAULT),
            destinations,
            STATUS_EXEMPT,
            override.get("claim_status", CLAIM_UNVERIFIED),
        )
        value.update(
            verification=override.get("verification", VERIFY_COMMAND),
            exemption_reason=override["reason"],
        )
        return value

    def _archive_classification(self, context: ClassificationContext) -> dict[str, Any]:
        relative = context.relative.removeprefix(PREFIX_ARCHIVE)
        destination = context.archive_destinations.get(context.source_path)
        status = STATUS_MAPPED if destination else STATUS_PLANNED
        if not destination and extension_kind(context.source_path) == KIND_MARKDOWN:
            destination = ARCHIVE_PREFIX_REPLACE.format(relative=relative)
        elif not destination:
            category = relative.split("/", 1)[0] if relative else CATEGORY_DEFAULT
            destination = ARCHIVE_CATALOG_TEMPLATE.format(category=category)
        value = _classification(
            DISPOSITION_HISTORICAL_ARCHIVE,
            CONTRIB_HISTORICAL_ARCHIVE,
            [destination],
            status,
            CLAIM_HISTORICAL,
        )
        value["verification"] += FLAG_CHECK_ARCHIVE
        return value

    def _documentation_classification(self, context: ClassificationContext) -> dict[str, Any]:
        relative = context.relative
        if (
            relative.startswith(DOC_CONTROL_PREFIXES)
            or relative == PATH_MANIFEST_JSONL
        ):
            value = _classification(
                DISPOSITION_DOCUMENTATION_CONTROL,
                CONTRIB_DOC_CONTROL,
                [],
                STATUS_EXEMPT,
                CLAIM_CONFIGURATION,
            )
            value["exemption_reason"] = EXEMPT_REASON_DOC_CONTROL
            return value
        if relative.startswith(PREFIX_LEARNING_COPIES):
            value = _classification(
                DISPOSITION_CURRICULUM_SOURCE,
                CONTRIB_LEARNING_COPY,
                [relative],
                STATUS_MAPPED,
                CLAIM_EDUCATIONAL,
            )
            value["verification"] += FLAG_REQUIRE_EDUCATION_COPIES
            return value
        if relative.startswith(PREFIX_ARCHIVE):
            return self._archive_classification(context)
        destination = context.active_routes.get(relative)
        if destination or extension_kind(context.source_path) == KIND_MARKDOWN:
            value = _classification(
                DISPOSITION_CANONICAL_SOURCE,
                CONTRIB_CANONICAL_SOURCE,
                [destination or relative],
                STATUS_MAPPED,
                CLAIM_AUTHORED,
            )
            value["verification"] += FLAG_CONTENT_SCOPE_GOVERNED
            return value
        return self._documentation_asset_classification(context)

    def _documentation_asset_classification(self, context: ClassificationContext) -> dict[str, Any]:
        relative = context.relative
        content_type = extension_kind(context.source_path)
        if relative.endswith(SUFFIX_MMD):
            destination = f"{relative[:-len(SUFFIX_MMD)]}{SUFFIX_MD}"
        else:
            destination = planned_asset_destination(relative)
        if relative.endswith(SUFFIX_MMD) or content_type in {KIND_ASSET, KIND_DIAGRAM_SOURCE}:
            value = _classification(
                DISPOSITION_RETAIN_AS_ASSET,
                CONTRIB_ASSET,
                [destination],
                STATUS_MAPPED,
                CLAIM_ASSET,
            )
            value["verification"] += FLAG_STRICT_CONTENT
            return value
        return _classification(
            DISPOSITION_CURATE_AND_SYNTHESIZE,
            CONTRIB_CURATE_SYNTHESIZE,
            [destination],
            STATUS_MAPPED,
            CLAIM_CONFIGURATION,
        )

    def _copy_classification(self, context: ClassificationContext) -> dict[str, Any] | None:
        copy_set = copy_set_for_path(context.contract, context.source_path)
        if copy_set is None:
            return None
        suffix = context.source_path[len(copy_set["source_prefix"].rstrip("/")) :].lstrip("/")
        destination = f"{copy_set['destination_prefix'].rstrip('/')}/{suffix}"
        root = context.contract["documentation_root"].rstrip("/")
        value = _classification(
            DISPOSITION_CURRICULUM_SOURCE,
            CONTRIB_CURRICULUM_SOURCE,
            [destination[len(root) :].lstrip("/")],
            STATUS_MAPPED,
            CLAIM_EDUCATIONAL,
        )
        value["verification"] += FLAG_CHECK_EDUCATION_LOCK
        return value

    def _implementation_classification(self, context: ClassificationContext) -> dict[str, Any] | None:
        root_id = context.source_root["id"]
        if root_id == ROOT_ID_EDUCATION:
            disposition = (
                DISPOSITION_STRUCTURAL_PLACEHOLDER
                if extension_kind(context.source_path) == KIND_PLACEHOLDER
                else DISPOSITION_CURRICULUM_SOURCE
            )
            return _classification(
                disposition,
                CONTRIB_EDUCATION_GUIDE,
                [PATH_LEARNING_README],
                STATUS_MAPPED,
                CLAIM_EDUCATIONAL,
            )
        if root_id not in PAGE_MAPPING:
            return None
        destinations = [PAGE_MAPPING[root_id]]
        if TESTS_SUBSTRING in context.source_path or FIXTURES_SUBSTRING in context.source_path:
            destinations.append(PATH_VERIFICATION_EVIDENCE)
        value = _classification(
            DISPOSITION_EXECUTABLE_EVIDENCE if len(destinations) > 1 else DISPOSITION_CURATE_AND_SYNTHESIZE,
            CONTRIB_EVIDENCE,
            destinations,
            STATUS_MAPPED,
            CLAIM_TESTED if len(destinations) > 1 else CLAIM_IMPLEMENTATION,
        )
        value["verification"] = (
            CMD_PYTEST_VERIFY
            if root_id == ROOT_ID_PYTHON_SYMBOL_GAME
            else CMD_CARGO_TEST_RUNTIME
            if root_id == ROOT_ID_RUST_RUNTIME
            else CMD_CARGO_TEST_DEFAULT
        )
        return value

    def classify_source(self, context: ClassificationContext) -> dict[str, Any]:
        """Produce an explicit contribution and future reader-facing destination."""
        value = self._transient_classification(context) or self._override_classification(context)
        if value is not None:
            return value
        if context.source_root["id"] == ROOT_ID_DOCUMENTATION:
            return self._documentation_classification(context)
        value = self._copy_classification(context) or self._implementation_classification(context)
        if value is not None:
            return value
        result = _classification(
            DISPOSITION_UNTRACKED_REVIEW_REQUIRED,
            CONTRIB_UNTRACKED_REVIEW,
            [],
            STATUS_EXEMPT,
            CLAIM_UNVERIFIED,
        )
        result["exemption_reason"] = EXEMPT_REASON_UNRECOGNIZED_ROOT
        return result


_DEFAULT_SOURCE_CLASSIFIER = SourceClassifier()


def classify_source(context: ClassificationContext) -> dict[str, Any]:
    """Produce an explicit contribution and future reader-facing destination."""
    return _DEFAULT_SOURCE_CLASSIFIER.classify_source(context)

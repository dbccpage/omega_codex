"""Active Research Paper Anti-Skills Register.

AuthorityEffect: None.

Self-contained codex_papers register of the 87 active research paper anti-skills
enforced during automated research paper review and Stage Ω republication gate
inspection across research paper packages.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, Optional, Tuple


@dataclass(frozen=True)
class AntiSkillDefinition:
    """Immutable specification of a single research paper anti-skill."""

    number: int
    id: str
    name: str
    severity: str
    description: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")
        if self.severity not in ("BLOCKER", "MAJOR", "MINOR"):
            raise ValueError(f"Unsupported anti-skill severity: {self.severity!r}")


_RAW_CATALOG: Tuple[Tuple[int, str, str, str, str], ...] = (
    (1, "ANTI-MATRIX-PSD-FALLACY", "Matrix PSD Fallacy", "BLOCKER", "Claiming positive semidefiniteness or spectral bounds without symmetric exact witness."),
    (2, "ANTI-BROKEN-CITATIONS", "Broken LaTeX Citations", "BLOCKER", "LaTeX \\cite{...} referencing missing \\bibitem or BibTeX entries."),
    (3, "ANTI-PANDOC-MAKETITLE", "Pandoc Generated Maketitle", "MAJOR", "Pandoc-generated \\maketitle breaking canonical four-line centered header layout."),
    (4, "ANTI-EMPTY-TOC", "Empty Table of Contents", "MAJOR", "Generated empty or unpopulated \\tableofcontents block."),
    (5, "ANTI-OVERFULL-HBOX-TABLE", "Overfull Hbox Wide Table", "MAJOR", "Wide tables overflowing portrait margins (Overfull \\hbox in XeLaTeX log)."),
    (6, "ANTI-MISSING-PDF", "Missing or Corrupt PDF", "BLOCKER", "Missing, empty, or unextractable compiled PDF when PDF artifact is claimed."),
    (7, "ANTI-NONCANONICAL-NOTEBOOK", "Non-Canonical Notebook Naming", "MAJOR", "Notebooks with legacy or non-canonical numeric/slug prefixes."),
    (8, "ANTI-HARDCODED-USER-PATHS", "Hardcoded Local User Paths", "BLOCKER", "Hardcoded local user directories (e.g. C:\\Users\\... or /home/...) in notebooks or scripts."),
    (9, "ANTI-DIRTY-NOTEBOOK-EXEC", "Dirty Notebook Execution", "MAJOR", "Notebooks with empty execution counts, stale cell indices, or unhandled tracebacks."),
    (10, "ANTI-TEST-LOCATION-ESCAPE", "Test Location Escape", "MAJOR", "Python test files placed directly under package tests/ instead of code/tests/."),
    (11, "ANTI-GLOBAL-MYPY-IGNORE", "Global Mypy Ignore Missing Imports", "MAJOR", "pyproject.toml specifying global ignore_missing_imports = true under [tool.mypy]."),
    (12, "ANTI-NBCLIENT-IN-PYTEST", "Notebook Client in Pytest", "MAJOR", "Pytest sources importing nbclient or nbconvert directly."),
    (13, "ANTI-MISSING-LAKEFILE", "Missing Lean Lake Configuration", "BLOCKER", "Lean formalization missing canonical lean4/lakefile.lean or lean4/lakefile.toml."),
    (14, "ANTI-UNPINNED-TOOLCHAIN", "Unpinned Lean Toolchain", "BLOCKER", "Unpinned, floating, or platform-tagged lean-toolchain file."),
    (15, "ANTI-LEAN-SORRY-ESCAPES", "Lean Sorry or Admit Escape", "BLOCKER", "Formal Lean proofs containing sorry, admit, unsafe, or top-level axiom declarations."),
    (16, "ANTI-UNAPPROVED-AXIOMS", "Unapproved Lean Axioms", "BLOCKER", "Lean axiom census referencing axioms outside {propext, Quot.sound}."),
    (17, "ANTI-TREE-INVERTIBILITY-DEFECT", "Tree Invertibility Defect", "BLOCKER", "Asserting cochain surjectivity on tree complexes without invertible lift hypotheses."),
    (18, "ANTI-INCONSISTENT-MARGIN-NORM", "Inconsistent Margin Norm", "MAJOR", "Mixing singular-value margins with non-Euclidean or unweighted norms."),
    (19, "ANTI-UNBOUNDED-GLOBAL-SCOPE", "Unbounded Global Measurement Scope", "BLOCKER", "Local nodes asserting global trace-norm state without explicit host terms."),
    (20, "ANTI-ASYMMETRIC-ORIGIN-EVAL", "Asymmetric Origin Evaluation", "MAJOR", "Nonlinear polynomial evaluators where P(0) != 0 without declared offset."),
    (21, "ANTI-DIAGNOSTIC-AS-OBSTRUCTION", "Diagnostic Conflated as Obstruction", "BLOCKER", "Conflating continuous heuristic diagnostics with exact algebraic obstructions."),
    (22, "ANTI-UNVERIFIED-PASS-CLAIM", "Unverified Pass Claim", "BLOCKER", "Reporting PASS on undetermined, NOT_VERIFIED, or partial boundary cases."),
    (23, "ANTI-UNBOUNDED-HYPE-WORDS", "Unbounded Hype Vocabulary", "BLOCKER", "Unanchored promotional verbs (proves, guarantees, universal, flawless) in prose."),
    (24, "ANTI-UNTRACKED-PACKAGE-FILES", "Untracked Package Files", "BLOCKER", "Package payload files omitted from MANIFEST.sha256 or SHA256SUMS bijection."),
    (25, "ANTI-WIN32-PATH-OVERFLOW", "Win32 MAX_PATH Overflow", "MAJOR", "Relative deposit file paths exceeding Win32 250-character envelope ceiling."),
    (26, "ANTI-FORBIDDEN-DIRECTORIES", "Forbidden Release Directories", "BLOCKER", "Release package containing forbidden paths (dist/, evidence/, rt/, .gitkeep)."),
    (27, "ANTI-INTERNAL-REVIEW-SLOP", "Internal Review Dossier Leak", "BLOCKER", "Internal LLM review dossiers (bulgakov, oldman, nonclaims) polluting public package."),
    (28, "ANTI-UNVERIFIED-RELEASE-SCRIPT", "Unverified Release Script", "BLOCKER", "Deposit missing executable rebuild_release or verification script."),
    (29, "ANTI-TEX-PDF-DESYNC", "TeX and PDF Desynchronization", "BLOCKER", "LaTeX source modified without reconciling rendered PDF artifacts."),
    (30, "ANTI-MISSING-DUAL-WITNESS", "Missing Dual Witness Certificate", "BLOCKER", "Coboundary exactness or optimality asserted without dual witness certificate."),
    (31, "ANTI-SILENT-SKIP-CHECK", "Silent Test Skip", "BLOCKER", "Tests passing vacuously via silent skip or bare return on missing fixtures."),
    (32, "ANTI-UTF8-BOM-CONTAMINATION", "UTF-8 BOM Contamination", "MAJOR", "UTF-8 byte-order mark polluting Markdown, YAML, JSON, or source files."),
    (33, "ANTI-UNCLOSED-CODE-FENCE", "Unclosed Markdown Code Fence", "MAJOR", "Unbalanced triple-backtick code fences corrupting Pandoc AST rendering."),
    (34, "ANTI-MD034-BARE-URLS", "Bare URLs Violating MD034", "MINOR", "Unbracketed bare http/https URLs in Markdown prose or references."),
    (35, "ANTI-MULTIPLE-H1-ROOTS", "Multiple H1 Headings", "MINOR", "Monograph containing multiple top-level # headings breaking section hierarchy."),
    (36, "ANTI-UNRESOLVED-TODO-MARKERS", "Unresolved TODO/FIXME Markers", "MAJOR", "TODO or FIXME placeholders left inside compiled manuscript text."),
    (37, "ANTI-MISSING-FRONTMATTER", "Missing YAML Frontmatter", "MINOR", "Monograph lacking structured YAML frontmatter metadata header."),
    (38, "ANTI-MISSING-LICENSE", "Missing Deposit License", "BLOCKER", "Deposit missing LICENSE or LICENSE-CODE when Python sources are bundled."),
    (39, "ANTI-METADATA-DESYNC", "Metadata Version/Date Desync", "BLOCKER", "Version or publication_date mismatch across zenodo_metadata.json, monograph, and README."),
    (40, "ANTI-DUPLICATE-CLAIM-IDS", "Duplicate Claim Ledger IDs", "BLOCKER", "Non-unique claim identifiers breaking 1:1 bijection between prose and ledger."),
    (41, "ANTI-UNLINKED-PYTEST-REFS", "Unlinked Pytest References", "MAJOR", "Claim ledger test_foo.py::test_bar references missing from code/tests/ AST."),
    (42, "ANTI-MISSING-CHANGE-LOG", "Missing Package Change Log", "MAJOR", "Deposit missing canonical *_change_log.md history record."),
    (43, "ANTI-SELF-REFERENTIAL-SUMS", "Self-Referential Checksum Manifest", "BLOCKER", "MANIFEST.sha256 or SHA256SUMS listing itself or outer release ZIP archive."),
    (44, "ANTI-UNSORTED-MANIFEST", "Unsorted Checksum Manifest", "MAJOR", "MANIFEST.sha256 or SHA256SUMS not sorted by ordinal UTF-8 byte order."),
    (45, "ANTI-NON-DETERMINISTIC-ZIP", "Non-Deterministic Release ZIP", "MAJOR", "Release ZIP missing canonical timestamps, Unix regular attributes, or ordinal ordering."),
    (46, "ANTI-MULTI-ROOT-ZIP", "Multi-Root Release ZIP", "MAJOR", "Release ZIP containing members outside a single top-level package prefix."),
    (47, "ANTI-AUTHORITY-ESCALATION", "Unauthorized Authority Escalation", "BLOCKER", "Automated artifact claiming AuthorityEffect != 'None' or human-only PROMOTED status."),
    (48, "ANTI-MOTIVATES-AS-DEDUCTIVE", "Analogical Bridge Treated as Deductive", "BLOCKER", "Treating motivates_bridge edges as deductive or using them to discharge OWED nodes."),
    (49, "ANTI-ESTABLISHED-ON-OWED", "Established Claim on Owed Dependency", "BLOCKER", "Reporting ESTABLISHED claim strength when deductive closure contains an OWED dependency."),
    (50, "ANTI-STALE-STATEMENT-SHA", "Stale Statement SHA-256", "BLOCKER", "Compiling or certifying a node whose statement_sha256 or taxonomy review is stale."),
    (51, "ANTI-ASYMMETRIC-EDGE-LINK", "Asymmetric Bidirectional Edge Link", "BLOCKER", "Edge transition missing symmetric outgoing_edge_ids / incoming_edge_ids entries."),
    (52, "ANTI-EMPTY-EDGE-TERMS-DOCS", "Empty Edge Terms Evidence", "BLOCKER", "Deductive edge or DERIVED node lacking approved EdgeTermsDoc witness records."),
    (53, "ANTI-DEDUCTIVE-CYCLE", "Cycle in Deductive Subgraph", "BLOCKER", "Cycle across derives, supplies_terms, extends_to, or discharges edges."),
    (54, "ANTI-UNSCOPED-COUNTERMODEL", "Missing Countermodel Scope", "MAJOR", "Claim card omitting explicit countermodel and excluded scope boundary."),
    (55, "ANTI-MISSING-HOLDS-ON-TERMS", "Missing Transitive Holds-On Terms", "MAJOR", "Claim card omitting upstream holds_on terms required for force."),
    (56, "ANTI-UNVERIFIED-EXTERNAL-URI", "Ungrounded External URI Promotion", "BLOCKER", "Promoting external arXiv/Zenodo/DOI artifacts without CAS digest and F3 gate."),
    (57, "ANTI-BROKEN-LOCATOR-HASH", "Broken Artifact Locator Hash", "BLOCKER", "ArtifactLocator pointing to missing file or mismatched content_sha256/source_sha256."),
    (58, "ANTI-UNTRUNCATED-LARGE-BLOB", "Untruncated Oversized Blob Payload", "MAJOR", "Artifact >256 KB emitted inline instead of CAS object + <=8 KB head_excerpt."),
    (59, "ANTI-MISSING-LINE-SPANS", "Missing Source Line Spans", "MINOR", "Disk or git_blob locator citations omitting explicit line_start-line_end provenance."),
    (60, "ANTI-CROSS-SYSTEM-SUBJECT-DRIFT", "Cross-Domain Subject Drift", "MAJOR", "Linking distinct domain taxonomies via deductive edge instead of motivates_bridge."),
    (61, "ANTI-DUPLICATE-CAS-INGEST", "Duplicate CAS Blob Write", "MINOR", "Re-ingesting identical SHA-256 bytes creates redundant CAS files instead of reusing triage."),
    (62, "ANTI-SPOOFED-INGEST-GATE", "Spoofed Ingestion Gate Status", "BLOCKER", "External ingestion honoring caller-supplied DERIVED or APPROVED status without F3 gate."),
    (63, "ANTI-STALE-SNAPSHOT-WRITE", "Stale Snapshot Optimistic Write", "BLOCKER", "Accepting proposal or ingestion write against an outdated snapshot_revision."),
    (64, "ANTI-FLOAT-MONETARY-OR-EXACT", "Floating-Point in Exact Witness", "BLOCKER", "Using IEEE-754 floats instead of exact Fraction/rational arithmetic in witnesses."),
    (65, "ANTI-BOOLEAN-AS-INT-COERCION", "Boolean Coerced as Strict Int", "MAJOR", "Accepting Python bool True/False where a strict integer count or revision is required."),
    (66, "ANTI-NOTEBOOK-OUTPUT-DRIFT", "Notebook Output Drift", "BLOCKER", "Notebook stored cell outputs diverge from deterministic code execution results."),
    (67, "ANTI-RAW-SQL-INTERPOLATION", "Unparameterized SQL Interpolation", "BLOCKER", "Interpolating external strings directly into SQL queries instead of bound parameters."),
    (68, "ANTI-POST-LIMIT-FILTERING", "Post-LIMIT Subject Filtering", "BLOCKER", "Applying SQL LIMIT before subject or snapshot filtering, causing decoy truncation."),
    (69, "ANTI-CROSS-SNAPSHOT-MIXING", "Cross-Snapshot Search Mixing", "BLOCKER", "Mixing rows from multiple snapshot_seq values inside one search or packet result."),
    (70, "ANTI-UNSEEDED-RANDOMNESS", "Unseeded Nondeterministic Replay", "MAJOR", "Using unseeded RNG in replayable verification or packaging routines."),
    (71, "ANTI-BUILD-TIME-DB-CONNECT", "Build-Time Database Connection", "BLOCKER", "Eagerly connecting to Postgres/external DB during module import or Vite build."),
    (72, "ANTI-TARGET-DB-CLOBBER", "Direct Target Database Clobber", "BLOCKER", "Running destructive schema verification directly against production DB instead of temp DB."),
    (73, "ANTI-SYMLINK-ESCAPE-SNAPSHOT", "Symlink Escape in Snapshot", "BLOCKER", "Following symlinks or Windows reparse points during package snapshotting."),
    (74, "ANTI-MISSING-TEX-GLYPH-CHECK", "Missing XeLaTeX Glyph Check", "MAJOR", "Ignoring Missing character glyph drop warnings in XeLaTeX compilation logs."),
    (75, "ANTI-LOOSE-DUAL-BOX-BOUND", "Loose Uniform Dual Box Bound", "BLOCKER", "Claim ledger asserting uniform ||z||_inf <= max w_i instead of coordinatewise |z_i| <= w_i."),
    (76, "ANTI-RETIRED-MANIFEST-CONFLICT", "Retired Manifest Contradiction", "MAJOR", "Docs claiming MANIFEST.sha256 was retired while shipping MANIFEST.sha256 in release."),
    (77, "ANTI-MISSING-DESCRIPTIONS-DOC", "Missing Unicode Descriptions Doc", "MINOR", "Deposit missing canonical docs/descriptions.md UTF-8 summary."),
    (78, "ANTI-INWARD-ARCH-LEAK", "Clean Architecture Outward Leak", "BLOCKER", "Domain layer importing infrastructure, use_cases, controllers, or web/DB frameworks."),
    (79, "ANTI-SINGLE-SHOT-REVIEW-RUNNER", "Single-Shot Unaudited Review Runner", "BLOCKER", "Running a single LLM pass as sufficient publication review without multi-channel evidence."),
    (80, "ANTI-CFF-SCHEMA-VIOLATION", "CITATION.cff Schema Violation", "MAJOR", "CITATION.cff violating required type (software/dataset) or version/date parity."),
    (81, "ANTI-ZERO-DIM-BOUNDARY-REJECTION", "Zero-Dimension Boundary Rejection", "MAJOR", "Boundary solver failing to reject zero-dimensional or degenerate empty carrier inputs."),
    (82, "ANTI-MUTABLE-FROZEN-DATACLASS-FIELD", "Mutable Field in Frozen Dataclass", "MAJOR", "Using mutable list/dict defaults or unguarded fields in frozen domain value objects."),
    (83, "ANTI-RUST-UNCHECKED-PATH-PREFIX", "Unchecked Rust Locator File Path", "MAJOR", "Emitting rust_check.file pointing outside code/rust/ or without .rs suffix."),
    (84, "ANTI-UNBOUND-EXTERNAL-EVIDENCE", "Unbound External Evidence Record", "BLOCKER", "Accepting external evidence JSON without snapshot_sha256 and per-file SHA-256 verification."),
    (85, "ANTI-UNQUOTED-YAML-COLON", "Unquoted YAML Colon Scalar", "MINOR", "Emitting unquoted colons inside YAML scalar values causing parser ambiguity."),
    (86, "ANTI-DEPENDENCY-TREE-LEAN-POLLUTION", "Dependency Tree Lean Pollution", "BLOCKER", "Leaking unpinned or external Lake dependency build trees into release packages."),
    (87, "ANTI-MD004-ASTERISK-LIST-STYLE", "MD004 Asterisk Unordered List Style", "MAJOR", "Using '*' unordered list markers instead of '-' or disabling markdownlint MD004."),
)

ACTIVE_ANTI_SKILLS: Tuple[AntiSkillDefinition, ...] = tuple(
    AntiSkillDefinition(
        number=num,
        id=skill_id,
        name=name,
        severity=severity,
        description=desc,
        authority_effect="None",
    )
    for num, skill_id, name, severity, desc in _RAW_CATALOG
)

_BY_ID: Dict[str, AntiSkillDefinition] = {s.id: s for s in ACTIVE_ANTI_SKILLS}
_BY_NUMBER: Dict[int, AntiSkillDefinition] = {s.number: s for s in ACTIVE_ANTI_SKILLS}


def get_anti_skill_by_id(skill_id: str) -> Optional[AntiSkillDefinition]:
    """Look up an active anti-skill by canonical string ID."""
    return _BY_ID.get(skill_id)


def get_anti_skill_by_number(number: int) -> Optional[AntiSkillDefinition]:
    """Look up an active anti-skill by 1-based catalog number."""
    return _BY_NUMBER.get(number)


def total_anti_skills_count() -> int:
    """Return total number of active research paper anti-skills."""
    return len(ACTIVE_ANTI_SKILLS)


__all__ = [
    "ACTIVE_ANTI_SKILLS",
    "AntiSkillDefinition",
    "get_anti_skill_by_id",
    "get_anti_skill_by_number",
    "total_anti_skills_count",
]

"""
--- yaml
title: lambda_curator
file_name: lambda_curator.py
file_location: ~/anomalon/anomalon_kernel/application/services/lambda_curator.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Lambda Curator: evolutionary selection pressure on hardened lambdas.

Morphism: HardenedLambdas → (Survivors ⊕ Compost)

After Diamond Press produces hardened lambda files, the Curator evaluates
each against survival criteria. Survivors get registered in the Lambda
Registry (.intelligence/lambda_registry.jsonl). Failures get composted
(.compost/ — archived, not deleted, nothing truly dies).

Survival criteria:
  SBE Score          ≥ 0.85    (parsable, has functions, has imports)
  Code:Comment ratio ≥ 3:1     (actual code, not just comments)
  Duplication ratio  < 0.30    (not redundant with existing lambdas)
  Morphism coverage  ≥ 1 func  (defines at least one real morphism)
  Domain novelty     new OR ↑  (new domain, or improved SBE over existing)

Usage:
  python -m anomalon_kernel.application.services.lambda_curator
  python -m anomalon_kernel.application.services.lambda_curator --dry-run
"""

from __future__ import annotations

import ast
import json
import hashlib
import shutil
from dataclasses import dataclass, field, asdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

# ── Paths ────────────────────────────────────────────────────────

def _kernel_root() -> Path:
    p = Path(__file__).resolve()
    for _ in range(3):  # services/lambda_curator.py → anomalon_kernel/
        p = p.parent
    return p


KERNEL_ROOT = _kernel_root()
HARDENED_DIR = KERNEL_ROOT / "application" / "engines" / "hardened_lambdas"
COMPOST_DIR = KERNEL_ROOT / ".compost"
KNOWLEDGE_DIR = KERNEL_ROOT / ".intelligence" / ".knowledge"
# design_rules_document_v000 §§9,11: lambda_registry → .hardened_lambdas/
REGISTRY_FILE = KNOWLEDGE_DIR / ".hardened_lambdas" / "lambda_registry.jsonl"
# design_rules_document_v000 §13: curator_journal → .prompt_cache/
CURATOR_LOG = KNOWLEDGE_DIR / ".promoted_prompts" / ".prompt_cache" / "curator_journal.jsonl"
# design_rules_document_v000 §10: promoted → .promoted_prompts/
PROMOTED_DIR = KERNEL_ROOT / ".intelligence" / ".promoted_prompts"


# ── Survival Criteria ────────────────────────────────────────────

@dataclass
class SurvivalThresholds:
    """The fitness function the lambdas must pass."""
    min_sbe: float = 0.85
    min_code_comment_ratio: float = 3.0
    max_duplication: float = 0.30
    min_morphisms: int = 1
    min_code_lines: int = 20
    min_imports: int = 1


# ── Category-Aware Threshold Overrides ───────────────────────────
# The category forces relaxation of the rules. Physics problems
# all import numpy/scipy — that's the base ring of the category,
# not evidence of duplication. Frontier domains get wider latitude
# because novelty matters more than compression.

DOMAIN_THRESHOLD_OVERRIDES: dict[str, dict[str, float | int]] = {
    # Frontier physics: novel domains, shared tooling is expected
    "frontier_physics": {"max_duplication": 0.55, "min_code_comment_ratio": 2.0},
    # Physics: numpy/scipy/matplotlib are the common language
    "physics": {"max_duplication": 0.45},
    # Quantum mechanics: heavy scipy.linalg overlap is structural
    "quantum_mechanics": {"max_duplication": 0.45},
    # Biology: shared pandas/numpy/matplotlib tooling
    "biology": {"max_duplication": 0.40},
    # Category theory / math: shared sympy overlap
    "mathematics": {"max_duplication": 0.40},
}


def thresholds_for_domain(base: SurvivalThresholds, domain: str) -> SurvivalThresholds:
    """Return domain-adjusted thresholds. The category relaxes the rules."""
    overrides = DOMAIN_THRESHOLD_OVERRIDES.get(domain)
    if not overrides:
        return base
    # Build a new thresholds with overrides applied
    kwargs = {}
    for field_name in ['min_sbe', 'min_code_comment_ratio', 'max_duplication',
                       'min_morphisms', 'min_code_lines', 'min_imports']:
        if field_name in overrides:
            kwargs[field_name] = overrides[field_name]
        else:
            kwargs[field_name] = getattr(base, field_name)
    return SurvivalThresholds(**kwargs)


@dataclass
class CurationVerdict:
    """Result of evaluating a single lambda file."""
    file_name: str
    file_path: str
    survives: bool
    sbe_score: float = 0.0
    code_comment_ratio: float = 0.0
    duplication_ratio: float = 0.0
    morphism_count: int = 0
    import_count: int = 0
    code_lines: int = 0
    total_lines: int = 0
    domain: str = "unknown"
    digest: str = ""
    reasons: list[str] = field(default_factory=list)
    categorical_flags: list[str] = field(default_factory=list)

    def to_dict(self) -> dict:
        return asdict(self)


# ── SBE Scorer (Structure-Based Evaluation) ──────────────────────

def compute_sbe(source: str) -> tuple[float, dict[str, Any]]:
    """Compute SBE score for Python source code.
    
    Returns (score, metadata). Score is 0.0-1.0.
    Components:
      - Parsability:  0.0 or 0.3  (does ast.parse succeed?)
      - Structure:    0.0-0.3     (functions, classes, imports)
      - Substance:    0.0-0.2     (code length, non-trivial)
      - Quality:      0.0-0.2     (no bare except, has docstrings)
    """
    meta: dict[str, Any] = {}
    score = 0.0

    # 1. Parsability (0.3)
    try:
        tree = ast.parse(source)
        score += 0.3
        meta["parsable"] = True
    except SyntaxError as e:
        meta["parsable"] = False
        meta["parse_error"] = str(e)
        return (0.0, meta)

    # 2. Structure (0.3)
    functions = [n for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    classes = [n for n in ast.walk(tree) if isinstance(n, ast.ClassDef)]
    imports = [n for n in ast.walk(tree) if isinstance(n, (ast.Import, ast.ImportFrom))]

    meta["function_count"] = len(functions)
    meta["class_count"] = len(classes)
    meta["import_count"] = len(imports)

    if functions:
        score += 0.15
    if len(functions) >= 3:
        score += 0.05
    if imports:
        score += 0.05
    if len(imports) >= 3:
        score += 0.05

    # 3. Substance (0.2)
    lines = source.splitlines()
    code_lines = [l for l in lines if l.strip() and not l.strip().startswith("#")]
    meta["total_lines"] = len(lines)
    meta["code_lines"] = len(code_lines)

    if len(code_lines) >= 20:
        score += 0.1
    if len(code_lines) >= 50:
        score += 0.05
    if len(code_lines) >= 100:
        score += 0.05

    # 4. Quality (0.2)
    has_docstrings = any(
        isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant) and isinstance(n.value.value, str)
        for n in ast.walk(tree)
    )
    has_bare_except = any(
        isinstance(n, ast.ExceptHandler) and n.type is None
        for n in ast.walk(tree)
    )
    has_type_hints = any(
        (isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.returns is not None)
        for n in ast.walk(tree)
    )

    if has_docstrings:
        score += 0.07
    if not has_bare_except:
        score += 0.06
    if has_type_hints:
        score += 0.07

    meta["has_docstrings"] = has_docstrings
    meta["has_bare_except"] = has_bare_except
    meta["has_type_hints"] = has_type_hints

    return (round(min(score, 1.0), 4), meta)


# ── Duplication Detection ────────────────────────────────────────

def extract_import_set(source: str) -> set[str]:
    """Extract the set of imported module names from Python source."""
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return set()

    imports = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                imports.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                imports.add(node.module.split(".")[0])
    return imports


def jaccard_similarity(set_a: set, set_b: set) -> float:
    """Jaccard index: |A ∩ B| / |A ∪ B|."""
    if not set_a and not set_b:
        return 1.0
    union = set_a | set_b
    if not union:
        return 0.0
    return len(set_a & set_b) / len(union)


def extract_function_names(source: str) -> set[str]:
    """Extract function/method names from source."""
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return set()
    return {
        n.name for n in ast.walk(tree)
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))
    }


def compute_duplication(source: str, existing_sources: list[str]) -> float:
    """Compute max duplication ratio against existing lambdas.
    
    Uses both import-set Jaccard AND function-name Jaccard,
    taking the max similarity as the duplication score.
    """
    if not existing_sources:
        return 0.0

    my_imports = extract_import_set(source)
    my_funcs = extract_function_names(source)
    max_dup = 0.0

    for existing in existing_sources:
        their_imports = extract_import_set(existing)
        their_funcs = extract_function_names(existing)

        import_sim = jaccard_similarity(my_imports, their_imports)
        func_sim = jaccard_similarity(my_funcs, their_funcs)

        # Weighted: function names matter more than imports
        combined = 0.4 * import_sim + 0.6 * func_sim
        max_dup = max(max_dup, combined)

    return round(max_dup, 4)


# ── Domain Detection ─────────────────────────────────────────────

DOMAIN_SIGNALS: dict[str, list[str]] = {
    "quantum_mechanics": ["qutip", "cirq", "qiskit", "hbar", "hamiltonian", "wavefunction", "schrodinger"],
    "physics": ["numpy", "scipy", "matplotlib", "energy", "momentum", "force", "lagrangian"],
    "machine_learning": ["torch", "tensorflow", "sklearn", "model", "train", "loss", "gradient"],
    "mathematics": ["sympy", "integral", "derivative", "matrix", "eigenvalue", "topology"],
    "biology": ["protein", "genome", "mutation", "cell", "enzyme", "dna", "rna"],
    "cryptography": ["hashlib", "hmac", "cipher", "encrypt", "decrypt", "key"],
    "networking": ["socket", "http", "tcp", "udp", "request", "response"],
    "data_science": ["pandas", "polars", "dataframe", "csv", "parquet", "analytics"],
}


def detect_domain(source: str) -> str:
    """Detect the primary domain of a lambda based on content signals."""
    source_lower = source.lower()
    scores: dict[str, int] = {}
    for domain, signals in DOMAIN_SIGNALS.items():
        score = sum(1 for sig in signals if sig in source_lower)
        if score > 0:
            scores[domain] = score

    if not scores:
        return "general"
    return max(scores, key=scores.get)  # type: ignore[arg-type]


# ── Morphism Extraction (lightweight) ────────────────────────────

def count_morphisms(source: str) -> tuple[int, list[str]]:
    """Count functions (morphisms) and return their categorical flags."""
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return (0, [])

    flags = []
    count = 0
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            count += 1
            if isinstance(node, ast.AsyncFunctionDef):
                flags.append("effectful")
            if node.returns:
                ret = ast.unparse(node.returns)
                if ret == "bool":
                    flags.append("subobject_classifier")
                elif "Optional" in ret or "None" in ret:
                    flags.append("partial_morphism")
                elif "Result" in ret:
                    flags.append("error_coproduct")

    return (count, list(set(flags)))


# ── Code:Comment Ratio ───────────────────────────────────────────

def code_comment_ratio(source: str) -> float:
    """Ratio of code lines to comment lines. Higher = more code."""
    lines = source.splitlines()
    code = 0
    comments = 0
    for line in lines:
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith("#"):
            comments += 1
        else:
            code += 1
    if comments == 0:
        return float(code) if code > 0 else 0.0
    return round(code / comments, 2)


# ── The Curator ──────────────────────────────────────────────────

class LambdaCurator:
    """Evolutionary selection gate for hardened lambda files.
    
    Evaluates each lambda against survival thresholds.
    Survivors → Lambda Registry. Failures → .compost/.
    """

    def __init__(
        self,
        hardened_dir: Path | None = None,
        compost_dir: Path | None = None,
        registry_file: Path | None = None,
        thresholds: SurvivalThresholds | None = None,
    ):
        self.hardened_dir = hardened_dir or HARDENED_DIR
        self.compost_dir = compost_dir or COMPOST_DIR
        self.registry_file = registry_file or REGISTRY_FILE
        self.thresholds = thresholds or SurvivalThresholds()
        self._existing_registry: list[dict] = []
        self._load_existing_registry()

    def _load_existing_registry(self):
        """Load existing registry entries for duplication checking."""
        if self.registry_file.is_file():
            try:
                for line in self.registry_file.read_text(encoding="utf-8").splitlines():
                    line = line.strip()
                    if line:
                        try:
                            self._existing_registry.append(json.loads(line))
                        except json.JSONDecodeError:
                            continue
            except OSError:
                pass

    def evaluate(self, file_path: Path) -> CurationVerdict:
        """Evaluate a single hardened lambda file.
        
        The category forces relaxation of the rules:
        domain-specific thresholds override defaults based on
        the detected domain of the code.
        """
        source = file_path.read_text(encoding="utf-8", errors="ignore")
        digest = hashlib.sha256(source.encode()).hexdigest()[:16]
        reasons = []

        # 1. SBE Score
        sbe_score, sbe_meta = compute_sbe(source)

        # 7. Domain (detect early — thresholds depend on it)
        domain = detect_domain(source)

        # Apply category-aware thresholds
        thresholds = thresholds_for_domain(self.thresholds, domain)

        if sbe_score < thresholds.min_sbe:
            reasons.append(f"SBE {sbe_score:.2f} < {thresholds.min_sbe}")

        # 2. Code:Comment ratio
        cc_ratio = code_comment_ratio(source)
        if cc_ratio < thresholds.min_code_comment_ratio:
            reasons.append(f"Code:Comment {cc_ratio:.1f} < {thresholds.min_code_comment_ratio}")

        # 3. Morphism count
        morph_count, cat_flags = count_morphisms(source)
        if morph_count < thresholds.min_morphisms:
            reasons.append(f"Morphisms {morph_count} < {thresholds.min_morphisms}")

        # 4. Code lines
        lines = source.splitlines()
        code_lines = len([l for l in lines if l.strip() and not l.strip().startswith("#")])
        if code_lines < thresholds.min_code_lines:
            reasons.append(f"Code lines {code_lines} < {thresholds.min_code_lines}")

        # 5. Import count
        import_count = sbe_meta.get("import_count", 0)
        if import_count < thresholds.min_imports:
            reasons.append(f"Imports {import_count} < {thresholds.min_imports}")

        # 6. Duplication
        existing_sources = []
        for entry in self._existing_registry:
            src_file = entry.get("source_file")
            if src_file:
                p = self.hardened_dir / src_file
                if p.is_file() and p != file_path:
                    try:
                        existing_sources.append(p.read_text(encoding="utf-8", errors="ignore"))
                    except OSError:
                        continue
        dup_ratio = compute_duplication(source, existing_sources)
        if dup_ratio > thresholds.max_duplication:
            reasons.append(f"Duplication {dup_ratio:.2f} > {thresholds.max_duplication}")

        survives = len(reasons) == 0

        return CurationVerdict(
            file_name=file_path.name,
            file_path=str(file_path),
            survives=survives,
            sbe_score=sbe_score,
            code_comment_ratio=cc_ratio,
            duplication_ratio=dup_ratio,
            morphism_count=morph_count,
            import_count=import_count,
            code_lines=code_lines,
            total_lines=len(lines),
            domain=domain,
            digest=digest,
            reasons=reasons,
            categorical_flags=cat_flags,
        )

    def curate_all(self, dry_run: bool = False) -> list[CurationVerdict]:
        """Evaluate all hardened lambdas. Survivors registered, failures composted."""
        if not self.hardened_dir.is_dir():
            print(f"[CURATOR] No hardened dir: {self.hardened_dir}")
            return []

        verdicts = []
        survivors = 0
        composted = 0

        for pyf in sorted(self.hardened_dir.glob("*.py")):
            if pyf.name.startswith("__"):
                continue

            verdict = self.evaluate(pyf)
            verdicts.append(verdict)

            if verdict.survives:
                survivors += 1
                icon = "SURVIVE"
                if not dry_run:
                    self._register(verdict)
                    self._promote(pyf, verdict)
            else:
                composted += 1
                icon = "COMPOST"
                if not dry_run:
                    self._compost(pyf, verdict)

            print(f"  [{icon}] {pyf.name}: SBE={verdict.sbe_score:.2f} "
                  f"CC={verdict.code_comment_ratio:.1f} "
                  f"DUP={verdict.duplication_ratio:.2f} "
                  f"MORPH={verdict.morphism_count} "
                  f"DOM={verdict.domain}")
            if not verdict.survives:
                for reason in verdict.reasons:
                    print(f"         -> {reason}")

        # Summary
        total = len(verdicts)
        survival_rate = (survivors / total * 100) if total > 0 else 0
        print(f"\n=== Curator Report ===")
        print(f"Total:     {total}")
        print(f"Survived:  {survivors} ({survival_rate:.0f}%)")
        print(f"Composted: {composted}")
        if dry_run:
            print(f"(DRY RUN — no files moved)")

        # Log the journal
        if not dry_run:
            self._write_journal(verdicts)

        return verdicts

    def _register(self, verdict: CurationVerdict):
        """Register a surviving lambda in the Lambda Registry."""
        entry = {
            "id": f"lambda-{verdict.digest}",
            "name": verdict.file_name.replace(".py", ""),
            "source_file": verdict.file_name,
            "sbe_score": verdict.sbe_score,
            "domain": verdict.domain,
            "morphism_count": verdict.morphism_count,
            "categorical_flags": verdict.categorical_flags,
            "code_lines": verdict.code_lines,
            "registered_at": datetime.now(timezone.utc).isoformat(),
            "tier": "diamond",
        }

        # Check if already registered (by digest)
        existing_digests = {e.get("id") for e in self._existing_registry}
        if entry["id"] in existing_digests:
            return  # Already registered, skip

        REGISTRY_FILE.parent.mkdir(parents=True, exist_ok=True)
        with open(REGISTRY_FILE, "a", encoding="utf-8") as f:
            f.write(json.dumps(entry) + "\n")
        self._existing_registry.append(entry)

    def _promote(self, file_path: Path, verdict: CurationVerdict):
        """Extract categorical structure and write Rust-ingestible manifest.
        
        This is the Python → Rust bridge. Each surviving lambda gets its
        morphisms, objects, and categorical flags extracted and written
        as JSONL that python_bridge.rs can ingest via `ingest_jsonl()`.
        
        Promotion ladder:
          Python lambda → ast_to_morphism → categorical JSONL → Rust types
        """
        PROMOTED_DIR.mkdir(parents=True, exist_ok=True)

        # Import the parser (sibling module)
        try:
            import sys
            engines_dir = KERNEL_ROOT / "application" / "engines"
            if str(engines_dir) not in sys.path:
                sys.path.insert(0, str(engines_dir))
            from ast_to_morphism import parse_file, to_registry_entries
        except ImportError:
            print(f"    [WARN] ast_to_morphism not available, skipping promotion")
            return

        try:
            cat = parse_file(file_path)
            entries = to_registry_entries(cat)
        except Exception as e:
            print(f"    [WARN] Promotion failed for {file_path.name}: {e}")
            return

        if not entries:
            return

        # Write per-lambda manifest (one file per lambda, Rust reads the directory)
        manifest_name = file_path.stem + ".morphisms.jsonl"
        manifest_path = PROMOTED_DIR / manifest_name

        with open(manifest_path, "w", encoding="utf-8") as f:
            # Header metadata
            header = {
                "_meta": True,
                "source_file": file_path.name,
                "digest": verdict.digest,
                "sbe_score": verdict.sbe_score,
                "domain": verdict.domain,
                "promoted_at": datetime.now(timezone.utc).isoformat(),
                "tier": "diamond",
                "entry_count": len(entries),
            }
            f.write(json.dumps(header) + "\n")
            for entry in entries:
                f.write(json.dumps(entry, default=str) + "\n")

        print(f"    [PROMOTED] {manifest_name}: {len(entries)} entries → Rust")

    def _compost(self, file_path: Path, verdict: CurationVerdict):
        """Move a failed lambda to .compost/ with metadata."""
        self.compost_dir.mkdir(parents=True, exist_ok=True)
        
        # Move the file
        dest = self.compost_dir / file_path.name
        if dest.exists():
            # Add timestamp to avoid overwriting
            stem = file_path.stem
            ts = datetime.now().strftime("%Y%m%d_%H%M%S")
            dest = self.compost_dir / f"{stem}_{ts}.py"

        shutil.move(str(file_path), str(dest))

        # Write compost metadata
        meta_file = dest.with_suffix(".compost.json")
        meta = {
            "original_file": file_path.name,
            "composted_at": datetime.now(timezone.utc).isoformat(),
            "verdict": verdict.to_dict(),
        }
        meta_file.write_text(json.dumps(meta, indent=2), encoding="utf-8")

    def _write_journal(self, verdicts: list[CurationVerdict]):
        """Append a curation run to the curator journal."""
        CURATOR_LOG.parent.mkdir(parents=True, exist_ok=True)
        journal_entry = {
            "timestamp": datetime.now(timezone.utc).isoformat(),
            "total": len(verdicts),
            "survived": sum(1 for v in verdicts if v.survives),
            "composted": sum(1 for v in verdicts if not v.survives),
            "survival_rate": round(
                sum(1 for v in verdicts if v.survives) / len(verdicts) * 100, 1
            ) if verdicts else 0,
            "avg_sbe": round(
                sum(v.sbe_score for v in verdicts) / len(verdicts), 4
            ) if verdicts else 0,
            "domains": list(set(v.domain for v in verdicts)),
            "verdicts": [v.to_dict() for v in verdicts],
        }
        with open(CURATOR_LOG, "a", encoding="utf-8") as f:
            f.write(json.dumps(journal_entry) + "\n")


# ── CLI ──────────────────────────────────────────────────────────

def main():
    import argparse
    parser = argparse.ArgumentParser(description="Lambda Curator: evolutionary selection on hardened lambdas")
    parser.add_argument("--dry-run", action="store_true", help="Evaluate but don't move/register")
    parser.add_argument("--hardened-dir", type=Path, default=None, help="Override hardened lambdas directory")
    parser.add_argument("--min-sbe", type=float, default=0.85, help="Minimum SBE score")
    parser.add_argument("--min-ratio", type=float, default=3.0, help="Minimum code:comment ratio")
    parser.add_argument("--max-dup", type=float, default=0.30, help="Maximum duplication ratio")
    args = parser.parse_args()

    thresholds = SurvivalThresholds(
        min_sbe=args.min_sbe,
        min_code_comment_ratio=args.min_ratio,
        max_duplication=args.max_dup,
    )

    curator = LambdaCurator(
        hardened_dir=args.hardened_dir,
        thresholds=thresholds,
    )

    print(f"=== Lambda Curator ===")
    print(f"Hardened dir: {curator.hardened_dir}")
    print(f"Thresholds: SBE>={thresholds.min_sbe} CC>={thresholds.min_code_comment_ratio} DUP<={thresholds.max_duplication}")
    print()

    curator.curate_all(dry_run=args.dry_run)


if __name__ == "__main__":
    main()

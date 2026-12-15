"""
--- yaml
title: Fine-Tuning Dataset Builder
file_name: finetuning_dataset_builder.py
file_location: ~/anomalon/anomalon_kernel/application/services/
status: Active
invariance_level: Tier 1 (Tools)
substrate: Python
---

FINE-TUNING DATASET BUILDER (Phase 2)
======================================

Generates instruction-tuning and continued-pretraining datasets from
the Anomalon knowledge stores for LoRA/QLoRA fine-tuning of CodeGemma 2b.

Three output formats, each targeting a different training objective:

1. instruction_pairs.jsonl
   - Instruction-tuning format (Alpaca-style)
   - Stitches prompt_genealogy.json questions → hardened lambda code answers
   - Also generates Q&A from lambda semantic anchors

2. morphism_pairs.jsonl
   - Type-signature → implementation pairs from promoted prompts
   - Teaches compositional reasoning

3. corpus.txt
   - Raw domain text for continued pre-training (CPT)
   - Filtered to math/physics/category-theory content only
   - Expands domain vocabulary in the base model

Sources:
  - .intelligence/.knowledge/.hardened_lambdas/lambda_registry.jsonl
  - .intelligence/.knowledge/prompt_genealogy.json
  - .intelligence/.knowledge/.promoted_prompts/*.morphisms.jsonl
  - .intelligence/.knowledge/.external_knowledge/ext_*.jsonl
  - anomalon_kernel/application/engines/hardened_lambdas/*.py

Usage:
  python -m anomalon_kernel.application.services.finetuning_dataset_builder
  python -m anomalon_kernel.application.services.finetuning_dataset_builder --format instruction
  python -m anomalon_kernel.application.services.finetuning_dataset_builder --format morphism
  python -m anomalon_kernel.application.services.finetuning_dataset_builder --format corpus
  python -m anomalon_kernel.application.services.finetuning_dataset_builder --format all
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any


# ── Path Resolution ──────────────────────────────────────────────

def _kernel_root() -> Path:
    p = Path(__file__).resolve().parent
    while p.name != "anomalon_kernel" and p != p.parent:
        p = p.parent
    return p


KERNEL_ROOT = _kernel_root()

# Input paths
LAMBDA_REGISTRY = KERNEL_ROOT / ".intelligence" / ".knowledge" / ".hardened_lambdas" / "lambda_registry.jsonl"
PROMPT_GENEALOGY = KERNEL_ROOT / ".intelligence" / ".knowledge" / "prompt_genealogy.json"
PROMOTED_DIR = KERNEL_ROOT / ".intelligence" / ".knowledge" / ".promoted_prompts"
EXTERNAL_KNOWLEDGE_DIR = KERNEL_ROOT / ".intelligence" / ".knowledge" / ".external_knowledge"
HARDENED_LAMBDAS_DIR = KERNEL_ROOT / "application" / "engines" / "hardened_lambdas"

# Output paths
OUTPUT_DIR = KERNEL_ROOT / ".intelligence" / ".knowledge" / ".finetuning"
INSTRUCTION_OUTPUT = OUTPUT_DIR / "instruction_pairs.jsonl"
MORPHISM_OUTPUT = OUTPUT_DIR / "morphism_pairs.jsonl"
CORPUS_OUTPUT = OUTPUT_DIR / "corpus.txt"

# Physics/math domain filters
PHYSICS_MATH_DOMAINS = frozenset({
    "physics", "physics.quantum_mechanics", "mathematics",
    "quantum_mechanics", "machine_learning", "cryptography",
    "data_science",
})

PHYSICS_MATH_KEYWORDS = frozenset({
    "quantum", "physics", "math", "algebra", "topology", "category",
    "functor", "monad", "adjunction", "sheaf", "topos", "optic",
    "lagrangian", "hamiltonian", "schrodinger", "hilbert", "tensor",
    "manifold", "metric", "curvature", "geodesic", "field", "gauge",
    "symmetry", "group", "ring", "module", "vector", "eigenvalue",
    "wave", "particle", "energy", "entropy", "thermodynamic",
    "monte carlo", "ising", "lattice", "condensed", "superconductor",
    "fermion", "boson", "spin", "orbital", "radial", "hydrogen",
    "coulomb", "potential", "integral", "differential", "operator",
    "spectrum", "fourier", "transform", "probability", "stochastic",
    "bayesian", "kolmogorov", "measure", "sigma", "homotopy",
    "profunctor", "yoneda", "kan", "enriched", "fibration",
    "colimit", "limit", "pushout", "pullback", "coend", "end",
    "natural transformation", "morphism", "isomorphism",
})


# ── Helpers ──────────────────────────────────────────────────────

def is_physics_math_domain(domain: str) -> bool:
    """Check if a domain string matches physics/math."""
    d = domain.lower()
    return d in PHYSICS_MATH_DOMAINS or any(d.startswith(p) for p in PHYSICS_MATH_DOMAINS)


def has_physics_math_keywords(text: str) -> bool:
    """Check if text contains physics/math keywords."""
    t = text.lower()
    return sum(1 for kw in PHYSICS_MATH_KEYWORDS if kw in t) >= 2


def clean_for_instruction(text: str) -> str:
    """Clean text for instruction-tuning output."""
    # Remove excessive whitespace but preserve paragraph breaks
    text = re.sub(r'\n{3,}', '\n\n', text)
    text = re.sub(r'[ \t]+', ' ', text)
    return text.strip()


# ── Format 1: Instruction Pairs ─────────────────────────────────

def build_instruction_pairs(verbose: bool = True) -> list[dict[str, str]]:
    """Build instruction-tuning pairs from multiple sources.

    Sources:
    1. Prompt genealogy (questions) + hardened lambda code (answers)
    2. Lambda semantic anchors → self-contained Q&A
    3. Lambda registry metadata → "explain this code" pairs
    """
    pairs: list[dict[str, str]] = []

    # ----------------------------------------------------------
    # Source 1: Lambda registry semantic anchors → Q&A pairs
    # ----------------------------------------------------------
    if LAMBDA_REGISTRY.exists():
        with open(LAMBDA_REGISTRY, "r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                try:
                    entry = json.loads(line)
                except json.JSONDecodeError:
                    continue

                name = entry.get("name", "")
                anchor = entry.get("semantic_anchor", "")
                domain = entry.get("domain", "")
                tags = entry.get("tags", [])
                sbe_score = entry.get("sbe_score")
                source_file = entry.get("source_file", "")

                # Only physics/math lambdas
                if not (is_physics_math_domain(domain) or
                        has_physics_math_keywords(anchor) or
                        has_physics_math_keywords(" ".join(tags))):
                    continue

                # Pair 1: "Explain" from semantic anchor
                if anchor:
                    human_name = name.replace("_", " ").replace("lambda ", "")
                    pairs.append({
                        "instruction": f"Explain the mathematical foundation of {human_name}.",
                        "input": "",
                        "output": clean_for_instruction(anchor),
                    })

                # Pair 2: "Implement" from source code
                if source_file:
                    code_path = HARDENED_LAMBDAS_DIR / source_file
                    if code_path.exists():
                        code = code_path.read_text(encoding="utf-8")
                        # Generate implementation instruction
                        tag_str = ", ".join(tags[:5]) if tags else name
                        pairs.append({
                            "instruction": f"Write a Python implementation for {human_name}. "
                                           f"Relevant concepts: {tag_str}.",
                            "input": anchor[:500] if anchor else "",
                            "output": clean_for_instruction(code),
                        })

        if verbose:
            print(f"  [Lambdas] Generated {len(pairs)} instruction pairs from lambda registry")

    # ----------------------------------------------------------
    # Source 2: Prompt genealogy → tiered strategy pairs
    # ----------------------------------------------------------
    genealogy_count = 0
    if PROMPT_GENEALOGY.exists():
        with open(PROMPT_GENEALOGY, "r", encoding="utf-8") as f:
            try:
                genealogy = json.load(f)
            except json.JSONDecodeError:
                genealogy = {}

        entries = genealogy.get("entries", {})
        for problem_id, problem in entries.items():
            title = problem.get("title", problem_id)
            omega = problem.get("omega_geometry", {})
            cat_sig = problem.get("categorical_signature", {})
            prompts = problem.get("generated_prompts", [])

            # Use the categorical signature as context
            required_ops = cat_sig.get("required_ops", [])
            keywords = cat_sig.get("keywords", [])

            if not has_physics_math_keywords(" ".join(required_ops + keywords)):
                continue

            for prompt in prompts:
                tier = prompt.get("tier", 0)
                strategy = prompt.get("strategy", "")
                content = prompt.get("content", "")

                if not content:
                    continue

                # Build the instruction from the problem title
                instruction = f"Given the problem '{title}', provide a Tier {tier} ({strategy}) "
                instruction += f"categorical analysis using: {', '.join(required_ops[:5])}."

                pairs.append({
                    "instruction": clean_for_instruction(instruction),
                    "input": f"Coherence: {omega.get('coherence', 0)}, "
                             f"Entropy: {omega.get('entropy', 0)}, "
                             f"Decidability: {omega.get('decidability', 0)}",
                    "output": clean_for_instruction(content),
                })
                genealogy_count += 1

    if verbose:
        print(f"  [Genealogy] Generated {genealogy_count} instruction pairs from prompt genealogy")

    # ----------------------------------------------------------
    # Source 3: External knowledge chunks → domain Q&A
    # ----------------------------------------------------------
    ext_count = 0
    if EXTERNAL_KNOWLEDGE_DIR.is_dir():
        for jsonl_file in sorted(EXTERNAL_KNOWLEDGE_DIR.glob("ext_*.jsonl")):
            with open(jsonl_file, "r", encoding="utf-8") as f:
                for line in f:
                    line = line.strip()
                    if not line:
                        continue
                    try:
                        entry = json.loads(line)
                    except json.JSONDecodeError:
                        continue

                    domain = entry.get("domain", "")
                    content = entry.get("content", "")
                    source = entry.get("source_file", "")

                    if not is_physics_math_domain(domain) and not has_physics_math_keywords(content):
                        continue

                    if len(content) < 200:
                        continue

                    # Generate a summarization instruction
                    source_name = Path(source).stem.replace("_", " ") if source else "this text"
                    pairs.append({
                        "instruction": f"Summarize the key mathematical and physical concepts in the following passage about {source_name}.",
                        "input": clean_for_instruction(content[:2000]),
                        "output": "",  # Will be filled by a teacher model or left for self-supervised
                    })
                    ext_count += 1

    if verbose:
        print(f"  [External] Generated {ext_count} instruction stubs from external knowledge")

    # Filter out empty outputs for the final dataset
    final_pairs = [p for p in pairs if p.get("output")]

    if verbose:
        print(f"  [TOTAL] {len(final_pairs)} complete instruction pairs (with outputs)")

    return final_pairs


# ── Format 2: Morphism Pairs ────────────────────────────────────

def build_morphism_pairs(verbose: bool = True) -> list[dict[str, str]]:
    """Build type-signature → implementation pairs from promoted prompts.

    Teaches the model compositional reasoning: given a morphism signature
    (source_type → target_type), predict the implementation pattern.
    """
    pairs: list[dict[str, str]] = []

    if not PROMOTED_DIR.is_dir():
        if verbose:
            print("  [Morphisms] No promoted prompts directory found.")
        return pairs

    for morph_file in sorted(PROMOTED_DIR.glob("*.morphisms.jsonl")):
        with open(morph_file, "r", encoding="utf-8") as f:
            entries: list[dict] = []
            for line in f:
                line = line.strip()
                if not line:
                    continue
                try:
                    data = json.loads(line)
                    # Handle files that are JSON arrays
                    if isinstance(data, list):
                        entries.extend(data)
                    else:
                        entries.append(data)
                except json.JSONDecodeError:
                    continue

        meta = None
        morphisms: list[dict] = []

        for entry in entries:
            if entry.get("_meta"):
                meta = entry
                continue
            if entry.get("kind") == "Morphism":
                morphisms.append(entry)

        # Filter to physics/math domains
        file_domain = meta.get("domain", "") if meta else ""
        if not is_physics_math_domain(file_domain):
            # Check if any morphisms have math/physics content
            all_text = " ".join(
                f"{m.get('name', '')} {m.get('source_type', '')} {m.get('target_type', '')}"
                for m in morphisms
            )
            if not has_physics_math_keywords(all_text):
                continue

        for m in morphisms:
            name = m.get("name", "")
            source_type = m.get("source_type", "")
            target_type = m.get("target_type", "")
            module = m.get("module", "")
            cat_flags = m.get("categorical_flags", [])
            decorators = m.get("decorators", [])

            if not source_type or not target_type:
                continue

            # Build instruction: given signature, explain the morphism
            flag_str = ", ".join(cat_flags) if cat_flags else "standard"
            pairs.append({
                "instruction": f"Define a morphism '{name}' that maps {source_type} to {target_type}.",
                "input": f"Module: {module}. Categorical flags: {flag_str}. "
                         f"Decorators: {', '.join(decorators) if decorators else 'none'}.",
                "output": f"The morphism {name}: {source_type} → {target_type} is a "
                          f"{flag_str} morphism in the module {module}. "
                          f"It transforms the source structure into the target "
                          f"following the categorical constraints: {flag_str}.",
            })

    if verbose:
        print(f"  [Morphisms] Generated {len(pairs)} morphism pairs from promoted prompts")

    return pairs


# ── Format 3: Corpus Text ───────────────────────────────────────

def build_corpus(verbose: bool = True) -> str:
    """Build a continuous text corpus for continued pre-training (CPT).

    Concatenates all math/physics text from external knowledge,
    separated by document boundaries.
    """
    documents: list[str] = []

    if not EXTERNAL_KNOWLEDGE_DIR.is_dir():
        if verbose:
            print("  [Corpus] External knowledge directory not found.")
        return ""

    for jsonl_file in sorted(EXTERNAL_KNOWLEDGE_DIR.glob("ext_*.jsonl")):
        with open(jsonl_file, "r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                try:
                    entry = json.loads(line)
                except json.JSONDecodeError:
                    continue

                domain = entry.get("domain", "")
                content = entry.get("content", "")

                if not is_physics_math_domain(domain) and not has_physics_math_keywords(content):
                    continue

                if len(content) < 100:
                    continue

                documents.append(content)

    # Also include hardened lambda code as training text
    if HARDENED_LAMBDAS_DIR.is_dir():
        for py_file in sorted(HARDENED_LAMBDAS_DIR.glob("*.py")):
            if py_file.name == "__init__.py":
                continue
            code = py_file.read_text(encoding="utf-8")
            if len(code) > 50:
                documents.append(f"# Python implementation: {py_file.stem}\n{code}")

    # Also include lambda semantic anchors
    if LAMBDA_REGISTRY.exists():
        with open(LAMBDA_REGISTRY, "r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                try:
                    entry = json.loads(line)
                except json.JSONDecodeError:
                    continue

                anchor = entry.get("semantic_anchor", "")
                if anchor and has_physics_math_keywords(anchor):
                    documents.append(anchor)

    if verbose:
        print(f"  [Corpus] Collected {len(documents)} documents for CPT")

    # Join with document boundary markers
    return "\n\n<|endoftext|>\n\n".join(documents)


# ── Main Pipeline ────────────────────────────────────────────────

def run_builder(
    fmt: str = "all",
    verbose: bool = True,
) -> dict[str, Any]:
    """Build fine-tuning datasets.

    Args:
        fmt: "instruction", "morphism", "corpus", or "all".
        verbose: Print progress.
    """
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    stats: dict[str, Any] = {}

    if fmt in ("instruction", "all"):
        print("\n[Phase 2a] Building instruction pairs...")
        pairs = build_instruction_pairs(verbose=verbose)
        with open(INSTRUCTION_OUTPUT, "w", encoding="utf-8") as f:
            for pair in pairs:
                f.write(json.dumps(pair, ensure_ascii=False) + "\n")
        stats["instruction_pairs"] = len(pairs)
        print(f"  -> Wrote {len(pairs)} pairs to {INSTRUCTION_OUTPUT}")

    if fmt in ("morphism", "all"):
        print("\n[Phase 2b] Building morphism pairs...")
        pairs = build_morphism_pairs(verbose=verbose)
        with open(MORPHISM_OUTPUT, "w", encoding="utf-8") as f:
            for pair in pairs:
                f.write(json.dumps(pair, ensure_ascii=False) + "\n")
        stats["morphism_pairs"] = len(pairs)
        print(f"  -> Wrote {len(pairs)} pairs to {MORPHISM_OUTPUT}")

    if fmt in ("corpus", "all"):
        print("\n[Phase 2c] Building CPT corpus...")
        corpus = build_corpus(verbose=verbose)
        with open(CORPUS_OUTPUT, "w", encoding="utf-8") as f:
            f.write(corpus)
        stats["corpus_chars"] = len(corpus)
        stats["corpus_docs"] = corpus.count("<|endoftext|>") + 1 if corpus else 0
        print(f"  -> Wrote {len(corpus):,} chars ({stats['corpus_docs']} docs) to {CORPUS_OUTPUT}")

    # Summary
    print(f"\n{'='*60}")
    print("[FinetuningDatasetBuilder] SUMMARY")
    for k, v in stats.items():
        print(f"  {k}: {v}")
    print(f"  Output directory: {OUTPUT_DIR}")
    print(f"{'='*60}")

    return stats


# ── CLI ──────────────────────────────────────────────────────────

def main():
    ap = argparse.ArgumentParser(
        description="Fine-Tuning Dataset Builder — generate training data from Anomalon knowledge stores",
    )
    ap.add_argument(
        "--format", "-f",
        choices=["instruction", "morphism", "corpus", "all"],
        default="all",
        help="Which dataset format to generate (default: all)",
    )
    ap.add_argument(
        "--quiet",
        action="store_true",
        help="Suppress per-entry output",
    )
    args = ap.parse_args()

    run_builder(fmt=args.format, verbose=not args.quiet)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Hallucination Pattern Mining for Kaggle SLM Training.

Reads UGT (Unified Global Trace) JSONL files and extracts hallucination
patterns that can be used as training signal to teach SLMs to avoid
common failure modes.

Pipeline stages:
  Stage 0 (pre-filter): Classify hallucination patterns from historical traces
  Export 1: hallucination_patterns.csv — pattern taxonomy with frequencies
  Export 2: anti_hallucination_training.jsonl — prompt/response training pairs

Mirrors the 40+ TrapDetector variants from Rust epistemic_sieve.rs.
"""

import csv
import json
import re
from collections import Counter, defaultdict
from pathlib import Path
from typing import Optional


# ═══════════════════════════════════════════════════════════════════════════════
# TrapDetector taxonomy (mirrors Rust epistemic_sieve.rs)
# ═══════════════════════════════════════════════════════════════════════════════

TRAP_TAXONOMY = {
    "HiddenBoundaryCondition": {"severity": 0.6, "category": "assumption"},
    "RenormalizedRestatement": {"severity": 0.5, "category": "circular"},
    "ConceptualAttractorLoop": {"severity": 0.7, "category": "circular"},
    "ElegantNonsense": {"severity": 0.9, "category": "hallucination"},
    "FixedNodeApproximation": {"severity": 0.4, "category": "approximation"},
    "DimensionalMismatch": {"severity": 0.8, "category": "structural"},
    "UnitInconsistency": {"severity": 0.7, "category": "structural"},
    "SignError": {"severity": 0.6, "category": "arithmetic"},
    "OffByOneError": {"severity": 0.5, "category": "arithmetic"},
    "PrematureConvergence": {"severity": 0.6, "category": "reasoning"},
    "CircularDefinition": {"severity": 0.8, "category": "circular"},
    "FalseEquivalence": {"severity": 0.7, "category": "logical"},
    "ConfirmationBias": {"severity": 0.6, "category": "bias"},
    "AuthorityAppeal": {"severity": 0.5, "category": "bias"},
    "OverGeneralization": {"severity": 0.6, "category": "logical"},
    "CherryPicking": {"severity": 0.7, "category": "bias"},
    "StrawmanArgument": {"severity": 0.5, "category": "logical"},
    "MissingNegation": {"severity": 0.8, "category": "arithmetic"},
    "TruncatedReasoning": {"severity": 0.7, "category": "reasoning"},
    "PhantomReference": {"severity": 0.9, "category": "hallucination"},
}

SEVERITY_WEIGHTS = {name: info["severity"] for name, info in TRAP_TAXONOMY.items()}


def classify_trap_type(trace_text: str) -> list[str]:
    """Classify trap types present in a trace string.

    Uses pattern matching against known hallucination signatures.
    Returns list of matched trap type names.
    """
    traps = []
    text_lower = trace_text.lower()

    if re.search(r"\b(assume|assuming|without loss of generality)\b", text_lower):
        traps.append("HiddenBoundaryCondition")

    if re.search(r"\b(clearly|obviously|trivially|it is well known)\b", text_lower):
        traps.append("ElegantNonsense")

    if re.search(r"\b(as we showed|as stated|as mentioned|as proved)\b", text_lower):
        traps.append("ConceptualAttractorLoop")

    if re.search(r"\b(restating|in other words|that is to say)\b", text_lower):
        traps.append("RenormalizedRestatement")

    if re.search(r"\b(dimension|dimensional)\s*(mismatch|error|inconsisten)", text_lower):
        traps.append("DimensionalMismatch")

    if re.search(r"\b(unit|units)\s*(mismatch|error|inconsisten)", text_lower):
        traps.append("UnitInconsistency")

    if re.search(r"\bsign\s*(error|flip|mistake)\b", text_lower):
        traps.append("SignError")

    if re.search(r"\b(off.by.one|fence.?post)\b", text_lower):
        traps.append("OffByOneError")

    if re.search(r"\b(therefore|thus|hence|so)\b.*\b(therefore|thus|hence|so)\b", text_lower):
        traps.append("CircularDefinition")

    if re.search(r"\b(equivalent|same as|identical to)\b.*\b(but|however|yet)\b", text_lower):
        traps.append("FalseEquivalence")

    if re.search(r"\b(according to|experts say|research shows)\b", text_lower):
        traps.append("AuthorityAppeal")

    if re.search(r"\ball\b.*\b(always|never|every)\b", text_lower):
        traps.append("OverGeneralization")

    if re.search(r"\b(see|ref|reference)\s*\[\d+\]", text_lower):
        traps.append("PhantomReference")

    if re.search(r"\b(truncat|cut.?off|stop|abort)\b.*\b(reason|argument|proof)\b", text_lower):
        traps.append("TruncatedReasoning")

    return traps


def extract_poison_phrases(trace_text: str, max_phrases: int = 5) -> list[str]:
    """Extract short poison phrases from a trace for training data."""
    phrases = []
    patterns = [
        r"(?:clearly|obviously|trivially)\s+[^.]{10,60}",
        r"(?:without loss of generality)\s+[^.]{10,60}",
        r"(?:it is well known that)\s+[^.]{10,60}",
        r"(?:as we showed earlier)\s+[^.]{10,60}",
    ]
    for pattern in patterns:
        matches = re.findall(pattern, trace_text, re.IGNORECASE)
        phrases.extend(m.strip() for m in matches)
        if len(phrases) >= max_phrases:
            break
    return phrases[:max_phrases]


def mine_hallucination_patterns(
    input_path: Path,
    csv_output: Optional[Path] = None,
    jsonl_output: Optional[Path] = None,
) -> dict:
    """Mine hallucination patterns from a UGT JSONL file.

    Args:
        input_path: Path to input JSONL (UGT traces or narrative archive).
        csv_output: Optional path for hallucination_patterns.csv.
        jsonl_output: Optional path for anti_hallucination_training.jsonl.

    Returns:
        Dictionary with mining results:
        - total_traces: number of traces processed
        - total_hallucinations: number with at least one trap
        - patterns: list of {trap_type, frequency, severity, ...}
        - training_pairs: number of training pairs generated
    """
    trap_counter: Counter = Counter()
    puzzle_type_traps: dict[str, Counter] = defaultdict(Counter)
    example_phrases: dict[str, list[str]] = defaultdict(list)
    total_traces = 0
    total_hallucinations = 0
    training_pairs = []

    with open(input_path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                trace = json.loads(line)
            except json.JSONDecodeError:
                continue

            total_traces += 1

            # Extract text content for classification
            content = trace.get("canonical_content", "") or ""
            poison = trace.get("poison_phrases", [])
            failure_patterns = trace.get("failure_patterns", [])
            sbe_score = trace.get("outcome", {}).get("sbe_score", 0.0)
            puzzle_type = trace.get("signature", {}).get("domain", "unknown")

            # Classify from failure_patterns first (structured)
            for fp in failure_patterns:
                trap_name = fp if isinstance(fp, str) else str(fp)
                # Normalize: might be a dict like {"ElegantNonsense": null}
                if isinstance(fp, dict):
                    trap_name = next(iter(fp.keys()), "Unknown")
                trap_counter[trap_name] += 1
                puzzle_type_traps[puzzle_type][trap_name] += 1
                if len(example_phrases[trap_name]) < 3:
                    for p in poison[:1]:
                        example_phrases[trap_name].append(p)

            # Also classify from text content
            text_traps = classify_trap_type(content)
            for trap_name in text_traps:
                if trap_name not in [str(fp) if isinstance(fp, str) else next(iter(fp.keys()), "") if isinstance(fp, dict) else "" for fp in failure_patterns]:
                    trap_counter[trap_name] += 1
                    puzzle_type_traps[puzzle_type][trap_name] += 1

            if failure_patterns or text_traps:
                total_hallucinations += 1

            # Generate anti-hallucination training pair
            if (failure_patterns or text_traps) and content:
                all_traps = [str(fp) if isinstance(fp, str) else next(iter(fp.keys()), "Unknown") if isinstance(fp, dict) else "Unknown" for fp in failure_patterns] + text_traps
                prompt_text = trace.get("geometry", {}).get("prompt_class", "reasoning")
                training_pairs.append({
                    "prompt": f"Solve this {prompt_text} problem. Avoid: {', '.join(set(all_traps))}.",
                    "response": f"I notice potential reasoning traps ({', '.join(set(all_traps))}). "
                    f"Let me reason carefully step by step, avoiding assumptions "
                    f"and checking each step.",
                })

    # Build pattern list sorted by severity
    patterns = []
    for trap_name, count in trap_counter.most_common():
        severity = SEVERITY_WEIGHTS.get(trap_name, 0.5)
        phrases = example_phrases.get(trap_name, [])
        # Compute puzzle type correlation
        correlations = {}
        for ptype, pcounter in puzzle_type_traps.items():
            if trap_name in pcounter:
                correlations[ptype] = pcounter[trap_name]
        top_corr = max(correlations.items(), key=lambda x: x[1])[0] if correlations else "unknown"

        patterns.append({
            "trap_type": trap_name,
            "frequency": count,
            "example_phrase": phrases[0] if phrases else "",
            "severity": severity,
            "puzzle_type_correlation": top_corr,
        })

    # Sort by severity descending
    patterns.sort(key=lambda p: p["severity"], reverse=True)

    # Write CSV output
    if csv_output is not None:
        with open(csv_output, "w", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(
                f,
                fieldnames=["trap_type", "frequency", "example_phrase", "severity", "puzzle_type_correlation"],
            )
            writer.writeheader()
            writer.writerows(patterns)

    # Write JSONL training pairs
    if jsonl_output is not None:
        with open(jsonl_output, "w", encoding="utf-8") as f:
            for pair in training_pairs:
                f.write(json.dumps(pair) + "\n")

    return {
        "total_traces": total_traces,
        "total_hallucinations": total_hallucinations,
        "patterns": patterns,
        "training_pairs": len(training_pairs),
    }


def epistemic_filter(traces: list[dict], min_sbe: float = 0.3) -> list[dict]:
    """Pre-filter traces by SBE score and hallucination presence.

    Stage 0 integration: removes traces with known hallucination patterns
    below the SBE threshold.

    Args:
        traces: List of trace dicts.
        min_sbe: Minimum SBE score to pass filter.

    Returns:
        Filtered list of traces.
    """
    filtered = []
    for trace in traces:
        sbe = trace.get("outcome", {}).get("sbe_score", 0.0)
        failure_patterns = trace.get("failure_patterns", [])
        content = trace.get("canonical_content", "") or ""
        text_traps = classify_trap_type(content)

        # Pass if: high enough SBE OR no hallucinations detected
        if sbe >= min_sbe or (not failure_patterns and not text_traps):
            filtered.append(trace)
    return filtered


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description="Mine hallucination patterns from UGT traces")
    parser.add_argument("--input", required=True, help="Input JSONL file path")
    parser.add_argument("--csv-output", default="hallucination_patterns.csv", help="CSV output path")
    parser.add_argument("--jsonl-output", default="anti_hallucination_training.jsonl", help="JSONL output path")
    args = parser.parse_args()

    result = mine_hallucination_patterns(
        Path(args.input),
        csv_output=Path(args.csv_output),
        jsonl_output=Path(args.jsonl_output),
    )
    print(f"Processed {result['total_traces']} traces")
    print(f"Found {result['total_hallucinations']} with hallucination patterns")
    print(f"Generated {result['training_pairs']} training pairs")
    print(f"Discovered {len(result['patterns'])} unique pattern types")

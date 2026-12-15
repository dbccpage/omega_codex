#!/usr/bin/env python3
"""OpenMathReasoning data loader.

Reads parquet files from the OpenMathReasoning dataset and converts them
to the trace format used by kaggle_inference.py for supplemental training.

Output format per trace:
    {"id": str, "prompt": str, "answer": str, "chain_of_thought": str}

Usage:
    from omr_loader import load_omr_traces, load_shard

    # Load all CoT shards
    traces = load_omr_traces("path/to/data/")

    # Load a single shard
    traces = load_shard("path/to/data/cot-00000-of-00144.parquet")
"""

import glob
import hashlib
import os
import sys


def _read_parquet(path: str) -> list[dict]:
    """Read a parquet file and return rows as list of dicts.

    Tries pyarrow first, falls back to pandas.
    """
    try:
        import pyarrow.parquet as pq

        table = pq.read_table(path)
        return table.to_pylist()
    except ImportError:
        pass

    try:
        import pandas as pd

        df = pd.read_parquet(path)
        return df.to_dict(orient="records")
    except ImportError:
        raise ImportError(
            "Neither pyarrow nor pandas is available. "
            "Install with: pip install pyarrow  OR  pip install pandas[parquet]"
        )


def get_schema(path: str) -> list[str]:
    """Return column names from a parquet file."""
    try:
        import pyarrow.parquet as pq

        schema = pq.read_schema(path)
        return schema.names
    except ImportError:
        pass

    try:
        import pandas as pd

        df = pd.read_parquet(path, nrows=0)
        return list(df.columns)
    except ImportError:
        raise ImportError(
            "Neither pyarrow nor pandas is available. "
            "Install with: pip install pyarrow  OR  pip install pandas[parquet]"
        )


def _count_reasoning_steps(text: str) -> int:
    """Count the number of reasoning steps in a CoT trace.

    Heuristic: counts lines that start with common step indicators
    (numbered steps, bullet points, "Step N:", "Therefore", etc.)
    """
    if not text:
        return 0

    step_count = 0
    for line in text.split("\n"):
        stripped = line.strip()
        if not stripped:
            continue
        # Numbered steps: "1.", "2.", etc.
        if len(stripped) > 1 and stripped[0].isdigit() and stripped[1] in ".)" :
            step_count += 1
        # "Step N:" pattern
        elif stripped.lower().startswith("step "):
            step_count += 1
        # Conclusion markers
        elif stripped.lower().startswith(("therefore", "thus", "hence", "so ")):
            step_count += 1
        # Bullet points
        elif stripped.startswith(("- ", "* ", "• ")):
            step_count += 1

    return step_count


def _make_trace_id(problem: str, index: int) -> str:
    """Generate a deterministic trace ID from problem text and index."""
    h = hashlib.md5(problem.encode("utf-8", errors="replace")).hexdigest()[:8]
    return f"omr_{h}_{index}"


def convert_row(row: dict, index: int) -> dict | None:
    """Convert a single OMR row to the kaggle_inference.py trace format.

    Expected OMR columns (discovered from data):
        - problem: the math problem text
        - generated_solution: the CoT reasoning trace
        - expected_answer: the final answer

    Returns dict with {id, prompt, answer, chain_of_thought} or None if
    required fields are missing.
    """
    # Map OMR columns to our format -- try multiple possible column names
    problem = row.get("problem") or row.get("question") or row.get("prompt") or ""
    solution = (
        row.get("generated_solution")
        or row.get("solution")
        or row.get("chain_of_thought")
        or ""
    )
    answer = (
        row.get("expected_answer")
        or row.get("answer")
        or row.get("final_answer")
        or ""
    )

    if not problem:
        return None

    return {
        "id": _make_trace_id(problem, index),
        "prompt": str(problem),
        "answer": str(answer) if answer else "",
        "chain_of_thought": str(solution) if solution else "",
    }


def load_shard(
    path: str,
    min_steps: int = 0,
) -> list[dict]:
    """Load a single parquet shard and convert to trace format.

    Args:
        path: Path to parquet file.
        min_steps: Minimum number of reasoning steps required. Traces with
            fewer steps are filtered out. Default 0 (no filtering).

    Returns:
        List of trace dicts with {id, prompt, answer, chain_of_thought}.
    """
    rows = _read_parquet(path)
    traces = []
    for i, row in enumerate(rows):
        trace = convert_row(row, i)
        if trace is None:
            continue
        if min_steps > 0:
            step_count = _count_reasoning_steps(trace["chain_of_thought"])
            if step_count < min_steps:
                continue
        traces.append(trace)
    return traces


def load_omr_traces(
    data_dir: str,
    min_steps: int = 3,
    max_shards: int | None = None,
    shard_pattern: str = "cot-*.parquet",
) -> list[dict]:
    """Load OpenMathReasoning CoT traces from all shards.

    Args:
        data_dir: Directory containing parquet shards.
        min_steps: Minimum reasoning steps per trace. Default 3.
        max_shards: Limit number of shards to read (for testing). None = all.
        shard_pattern: Glob pattern for shard files. Default "cot-*.parquet".

    Returns:
        List of trace dicts with {id, prompt, answer, chain_of_thought}.
    """
    pattern = os.path.join(data_dir, shard_pattern)
    shard_files = sorted(glob.glob(pattern))

    if not shard_files:
        raise FileNotFoundError(
            f"No parquet files matching '{shard_pattern}' in {data_dir}"
        )

    if max_shards is not None:
        shard_files = shard_files[:max_shards]

    all_traces = []
    for shard_path in shard_files:
        traces = load_shard(shard_path, min_steps=min_steps)
        all_traces.extend(traces)

    return all_traces


def main():
    """CLI: load and summarize OMR data."""
    data_dir = (
        sys.argv[1]
        if len(sys.argv) > 1
        else os.path.join(
            os.path.dirname(__file__), "..", "OpenMathReasoning", "data"
        )
    )

    print(f"Loading from: {data_dir}")

    # Read schema from first shard
    pattern = os.path.join(data_dir, "cot-*.parquet")
    shards = sorted(glob.glob(pattern))
    if not shards:
        print(f"No CoT shards found in {data_dir}")
        sys.exit(1)

    print(f"Found {len(shards)} CoT shards")
    schema = get_schema(shards[0])
    print(f"Schema: {schema}")

    # Load first shard as sample
    traces = load_shard(shards[0], min_steps=3)
    print(f"First shard: {len(traces)} traces (min_steps=3)")

    if traces:
        t = traces[0]
        print(f"\nSample trace:")
        print(f"  id: {t['id']}")
        print(f"  prompt: {t['prompt'][:100]}...")
        print(f"  answer: {t['answer'][:100]}")
        print(f"  chain_of_thought: {t['chain_of_thought'][:200]}...")


if __name__ == "__main__":
    main()

# src/orchestration/compiler.py
import json
import pathlib
from typing import Any, Dict

from pydantic import ValidationError

from ..core.signing.merkle import MerkleBatchSigner
from ..models.manifest import GoalHash, LambdaID, Manifest, PolicyID

# Note: Paths would be dynamic in production, hardcoded here for reference "playbook"
MARKDOWN_PATH = pathlib.Path("sprint.md")
MANIFEST_PATH = pathlib.Path("src/sprints/001/sprint.manifest.json")
SIGNATURE_PATH = pathlib.Path("src/sprints/001/sprint.manifest.sig")

def _extract_json_blocks(md_text: str) -> Dict[str, Any]:
    """
    Pull out fenced ```json blocks and return a dict keyed by the heading
    that precedes them (lower-cased, stripped).
    """
    import re
    pattern = re.compile(
        r"##\s*(?P<header>[\w\s]+)\s*```json\s*(?P<body>{.*?})\s*```",
        re.DOTALL | re.IGNORECASE,
    )
    blocks = {}
    for m in pattern.finditer(md_text):
        header = m.group("header").strip().lower()
        body = json.loads(m.group("body"))
        blocks[header] = body
    return blocks

def compile_manifest() -> Manifest:
    # ensuring we read from a mocked path or actual path depending on context
    if not MARKDOWN_PATH.exists():
         raise RuntimeError(f"Markdown file not found at {MARKDOWN_PATH}")

    md = MARKDOWN_PATH.read_text(encoding="utf-8")
    blocks = _extract_json_blocks(md)

    # ------------------------------------------------------------------
    # 1. Validate presence of required sections
    # ------------------------------------------------------------------
    required = {"goals", "lambdas", "constraints"}
    missing = required - blocks.keys()
    if missing:
        raise RuntimeError(f"Missing required JSON blocks in markdown: {missing}")

    # ------------------------------------------------------------------
    # 2. Build the Manifest instance (Pydantic validates schema)
    # ------------------------------------------------------------------
    try:
        manifest = Manifest(
            goals=[GoalHash.from_text(g) for g in blocks["goals"]["goals"]],
            lambdas=[LambdaID(l) for l in blocks["lambdas"]["lambdas"]],
            constraints=[PolicyID(p) for p in blocks["constraints"]["constraints"]],
        )
    except ValidationError as exc:
        raise RuntimeError(f"Manifest validation failed: {exc}") from exc

    # ------------------------------------------------------------------
    # 3. Serialize to canonical JSON (sorted keys, no whitespace)
    # ------------------------------------------------------------------
    canonical = manifest.json(sort_keys=True, separators=(",", ":")).encode()
    # In this reference code, we simulate writing.
    # MANIFEST_PATH.write_bytes(canonical)

    # ------------------------------------------------------------------
    # 4. Sign the manifest with a batched Merkle tree
    # ------------------------------------------------------------------
    signer = MerkleBatchSigner()
    root, signature = signer.sign_batch([canonical])  # single-item batch for now
    manifest.merkle_root = root.hex()

    # Overwrite with the signed version
    # MANIFEST_PATH.write_text(manifest.json(indent=2, sort_keys=True))
    # SIGNATURE_PATH.write_bytes(signer.get_batch_proof())

    return manifest

"""Atomic filesystem store for prompt improvement receipts (runtime layer only)."""

from __future__ import annotations

import json
import os
import tempfile
from pathlib import Path
from typing import Any, Mapping

from omega_prompt_packets.canonical import digest_payload


def _receipt_digest(payload: Mapping[str, Any]) -> str | None:
    return payload.get("receipt_blake3") or payload.get("receipt_sha256")


def _payload_without_digest(payload: Mapping[str, Any]) -> dict[str, Any]:
    return {
        k: v
        for k, v in payload.items()
        if k not in {"receipt_sha256", "receipt_blake3"}
    }


def write_receipt_json(
    root: str | Path,
    receipt_sha256: str,
    payload: Mapping[str, Any],
) -> Path:
    """Write receipt atomically under root / receipts / <digest>.json."""
    root_path = Path(root)
    dest_dir = root_path / "receipts"
    dest_dir.mkdir(parents=True, exist_ok=True)
    dest = dest_dir / f"{receipt_sha256}.json"
    body = dict(payload)
    expected = _receipt_digest(body)
    if expected and expected != receipt_sha256:
        raise ValueError("receipt digest path/key mismatch")
    data = json.dumps(body, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    fd, tmp_name = tempfile.mkstemp(prefix=".receipt_", dir=str(dest_dir))
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(data)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(tmp_name, dest)
    finally:
        if os.path.exists(tmp_name):
            try:
                os.unlink(tmp_name)
            except OSError:
                pass
    return dest


def write_receipt_yaml(
    root: str | Path,
    receipt_sha256: str,
    payload: Mapping[str, Any],
) -> Path:
    """YAML projection of the same canonical payload (hash over JSON, not YAML)."""
    try:
        import yaml
    except ImportError as error:  # pragma: no cover
        raise RuntimeError("PyYAML required for YAML projection") from error

    root_path = Path(root)
    dest_dir = root_path / "receipts"
    dest_dir.mkdir(parents=True, exist_ok=True)
    dest = dest_dir / f"{receipt_sha256}.yaml"
    clean = _payload_without_digest(payload)
    recomputed = digest_payload(clean)
    if recomputed != receipt_sha256:
        raise ValueError(
            "YAML projection refused: receipt digest does not bind payload"
        )
    text = yaml.safe_dump(dict(payload), sort_keys=True, allow_unicode=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".receipt_", dir=str(dest_dir))
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(text)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(tmp_name, dest)
    finally:
        if os.path.exists(tmp_name):
            try:
                os.unlink(tmp_name)
            except OSError:
                pass
    return dest


def load_receipt_json(path: str | Path) -> dict[str, Any]:
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError("receipt must be a JSON object")
    clean = _payload_without_digest(data)
    expected = _receipt_digest(data)
    if expected != digest_payload(clean):
        raise ValueError("receipt tamper detected: hash mismatch")
    return data


__all__ = ["load_receipt_json", "write_receipt_json", "write_receipt_yaml"]

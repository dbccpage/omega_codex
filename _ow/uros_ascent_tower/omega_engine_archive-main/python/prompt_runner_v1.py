"""Prompt pipeline runner (P9): packetize → diagnose → improve → verify → write receipts."""

from __future__ import annotations

import json
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

from omega_hashes import blake3_hex
from omega_prompt_packets import (
    diagnose_and_improve_prompt_v1,
    packetize_prompt_v1,
    verify_prompt_receipt_v1,
)
from omega_pipelines.worker_plane_v1 import atomic_write_text


def run_prompt_input_v1(
    source: str | Path | None = None,
    *,
    text: str | None = None,
    stdin: bool = False,
    output_dir: str | Path | None = None,
    include_text: bool = False,
    max_workers: int = 1,
) -> dict[str, Any]:
    """Run one prompt text, a packet file, or a directory of prompt jobs."""
    if text is not None:
        return _run_one_text(text, output_dir=output_dir, include_text=include_text)
    if stdin:
        return _run_one_text(
            sys.stdin.read(), output_dir=output_dir, include_text=include_text
        )
    if source is None:
        raise ValueError("source, text, or stdin required")
    path = Path(source)
    if path.is_file():
        raw = path.read_text(encoding="utf-8")
        # Packet file: if JSON wire, re-verify; else treat as prompt text
        if (
            path.suffix.lower() in {".json", ".yaml", ".yml"}
            and "schema_version" in raw[:200]
        ):
            try:
                payload = json.loads(raw)
                receipt = verify_prompt_receipt_v1(payload)
                return {
                    "status": "VERIFIED_EXISTING",
                    "receipt_blake3": receipt.receipt_blake3,
                    "authority_effect": "None",
                }
            except Exception:
                pass
        return _run_one_text(
            raw,
            output_dir=output_dir or path.parent / "receipts",
            include_text=include_text,
            job_id=path.stem,
        )
    if path.is_dir():
        jobs = sorted(
            p
            for p in path.iterdir()
            if p.is_file() and p.suffix.lower() in {".txt", ".md", ".prompt"}
        )
        out_root = Path(output_dir) if output_dir else path / "receipts"
        results: list[dict[str, Any]] = []
        if max_workers <= 1:
            for job in jobs:
                results.append(
                    _run_one_text(
                        job.read_text(encoding="utf-8"),
                        output_dir=out_root,
                        include_text=include_text,
                        job_id=job.stem,
                    )
                )
        else:
            with ThreadPoolExecutor(max_workers=max_workers) as pool:
                futs = {
                    pool.submit(
                        _run_one_text,
                        job.read_text(encoding="utf-8"),
                        output_dir=out_root,
                        include_text=include_text,
                        job_id=job.stem,
                    ): job
                    for job in jobs
                }
                for fut in as_completed(futs):
                    results.append(fut.result())
        results.sort(key=lambda r: r.get("job_id", ""))
        manifest = {
            "schema_version": "omega.prompt_run_manifest.v1",
            "jobs": results,
            "authority_effect": "None",
        }
        manifest["manifest_blake3"] = blake3_hex(
            json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode()
        )
        atomic_write_text(
            out_root / "run_manifest.json",
            json.dumps(manifest, indent=2, sort_keys=True) + "\n",
        )
        return manifest
    raise FileNotFoundError(path)


def _run_one_text(
    text: str,
    *,
    output_dir: str | Path | None,
    include_text: bool,
    job_id: str | None = None,
) -> dict[str, Any]:
    packet = packetize_prompt_v1(text)
    receipt = diagnose_and_improve_prompt_v1(text, include_text=include_text)
    verified = verify_prompt_receipt_v1(receipt.payload)
    result = {
        "status": "COMPLETE",
        "job_id": job_id or packet.core.packet_id.hex_digest[:16],
        "packet_id": packet.core.packet_id.hex_digest,
        "shape_id": packet.core.shape_id.hex_digest,
        "content_blake3": packet.core.content_blake3,
        "receipt_blake3": verified.receipt_blake3,
        "authority_effect": "None",
        "evidence_class": "DiagnosticOnly",
    }
    if output_dir is not None:
        out = Path(output_dir)
        out.mkdir(parents=True, exist_ok=True)
        # Idempotent resume: skip rewrite if same receipt exists
        target = out / f"{result['job_id']}.receipt.json"
        if target.exists():
            existing = json.loads(target.read_text(encoding="utf-8"))
            if existing.get("receipt_blake3") == verified.receipt_blake3:
                result["status"] = "RESUMED_IDEMPOTENT"
                return result
        atomic_write_text(
            target,
            json.dumps(verified.payload, indent=2, sort_keys=True) + "\n",
        )
        result["receipt_path"] = str(target)
    return result


__all__ = ["run_prompt_input_v1"]

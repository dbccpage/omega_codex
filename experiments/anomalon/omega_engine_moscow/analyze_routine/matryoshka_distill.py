"""Matryoshka-doll v1.3 invariant distillation runner (Woland Retinue Amended M-01..M-08).

Implements:
- M-01: Wave 0 uses strictly the 5 surviving original omega_engine/moscow docs
  (never 002_first_consolidation.md or 003_kwik_kwio_and_matryoshka_design.md),
  rejects extra roots, rejects empty extraction, and marks capped runs PARTIAL.
- M-02: Source custody via git_head + per-file sha256 + runner digest + snapshots for
  dirty/untracked files; caches bind full canonical record payloads.
- M-03: Enforces verification authority (rejects docs/example-only/untrusted procedures).
- M-04: L4 receives L0 source excerpts + parent_ids lineage and requires sourced dicts.
- M-05: Emits fold_receipts.jsonl auditing X_i = K_i + M_i + C_i + E_i, separating
  partition_valid, lineage_valid, and has_unresolved_debt, and quarantining orphans.
- M-06: Preserves origin_root, ancestry, lineage_id, and retained_path on duplicate_sha256.
- M-07: Classifies source modality (code/test before receipt) and rejects mixed-modality merges.
- M-08: Excludes the union of all contributing L2 model families from L3 audits.
- Unified records.jsonl + deterministic JSON/Markdown projections + --stop-after ablation.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import collections
import copy
import concurrent.futures
import csv
import datetime as dt
import hashlib
import json
import os
import re
import shutil
import ssl
import subprocess
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

DEFAULT_FREE_MODELS = [
    "meta/muse-ember-1.1:free",
    "nvidia/nemotron-3.5-super-vl:free",
    "nvidia/nemotron-3-ultra-550b-a55b:free",
    "recursive/flint-v1.1:free",
]

HELD_OUT_FINAL_MODELS = [
    "google/gemini-3.8-flash",
    "deepseek/deepseek-v4-flash-0731",
    "meta/muse-ember",
]

WAVE_PRESETS: dict[str, list[str]] = {
    "1": ["root_notes", "omega_engine", "os", "cogops", "pciv", "eis", "operads", "woland"],
    "2": ["anacouncils", "govt", "operations", "applications"],
    "3": ["pfp", "symbol_game", "agents"],
}

# M-01: Strict original sources only — 002 and 003 stay outside Wave 0 extraction.
WAVE0_PATHS = {
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/001_the_omega_engine.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/textbook.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/the_white_barn.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/unified_narrative_system.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/unified_trace_system.md",
}

ALLOWED_KINDS = {
    "primitive",
    "definition",
    "law",
    "invariant",
    "operation",
    "obstruction",
    "fence",
    "negative_control",
    "design_decision",
    "open_question",
}

ALLOWED_STATUSES = {
    "RECOVERED",
    "CORROBORATED",
    "FORMALIZED",
    "VERIFIED",
    "CONTESTED",
    "SUPERSEDED",
    "UNRESOLVED",
}

ALLOWED_MODALITIES = {"design", "implementation", "test", "receipt"}

OPENROUTER_URL = "https://openrouter.ai/api/v1/chat/completions"

SKIP_PATH_FRAGMENTS = (
    "/runs/",
    "/receipts/",
    "/bundles/",
    "/dag/reviews/",
    "/tower_evidence/",
    "/__pycache__/",
    "/target/",
    "/.git/",
    "/.lake/",
    "/_archive/",
)

SKIP_DIR_NAMES = {"__pycache__", "target", ".git", ".lake", "node_modules", ".pytest_cache"}

CONTEXT_TOKEN_LIMIT = 64000
CALIBRATION_FORBIDDEN_PATHS = (
    "woland/002_first_consolidation.md",
    "woland/003_kwik_kwio_and_matryoshka_design.md",
)
CALIBRATION_FORBIDDEN_MARKERS = ("CALIBRATION_CONCEPTS",)
PASS_RE = re.compile(r"\bPASS(?:ED)?\b|test result: ok", re.I)
FAIL_RE = re.compile(r"\bFAIL(?:ED|URE)?\b|\bERROR\b|\bPANIC", re.I)

CALIBRATION_CONCEPTS = [
    ("Perception", "perception"),
    ("Primitive Difference", "primitive difference"),
    ("Obstruction", "obstruction"),
    ("Purity mismatch (section 14)", "purity"),
    ("March composition gap (Text -> Trace)", "text -> trace"),
    ("The White Barn roles", "white barn"),
    ("Unified Narrative / Trace (UNS/UGT)", "unified"),
    ("Compost / failure mining", "compost"),
    ("Crystallization", "crystallization"),
]


class BudgetObstruction(RuntimeError):
    """R07: a model request would exceed the declared context budget."""


class CalibrationLeak(RuntimeError):
    """R09: a prompt referenced a calibration instrument."""


class FoldRejected(ValueError):
    """R05: a fold broke conservation (multi-disposition or foreign lineage)."""


def estimate_tokens(text: str) -> int:
    return (len(text.encode("utf-8")) + 2) // 3


def check_prompt_gates(system_prompt: str, user_prompt: str, max_tokens: int) -> None:
    blob = system_prompt + "\n" + user_prompt
    for marker in CALIBRATION_FORBIDDEN_MARKERS:
        if marker in blob:
            raise CalibrationLeak(f"R09: prompt contains calibration marker {marker!r}")
    for line in blob.splitlines():
        if line.startswith("===== FILE:") and any(p in line for p in CALIBRATION_FORBIDDEN_PATHS):
            raise CalibrationLeak(f"R09: calibration instrument attached to a prompt: {line[:160]}")
    need = estimate_tokens(system_prompt) + estimate_tokens(user_prompt) + max_tokens
    if need > CONTEXT_TOKEN_LIMIT:
        raise BudgetObstruction(
            f"R07: request needs ~{need} tokens (input+reserved output) > limit {CONTEXT_TOKEN_LIMIT}"
        )


def prompt_fits(system_prompt: str, user_prompt: str, max_tokens: int = 8192) -> bool:
    try:
        check_prompt_gates(system_prompt, user_prompt, max_tokens)
    except BudgetObstruction:
        return False
    return True


def find_repo_root(start: Path) -> Path:
    cur = start.resolve()
    for p in [cur, *cur.parents]:
        if (p / ".git").exists() and (p / "experiments" / "anomalon" / "omega_engine_moscow").is_dir():
            return p
    raise RuntimeError("Could not locate omega_codex_1 repo root.")


def parse_porcelain_z(data: bytes) -> set[str]:
    parts = data.split(b"\0")
    paths: set[str] = set()
    i = 0
    while i < len(parts):
        ent = parts[i]
        i += 1
        if len(ent) < 4:
            continue
        xy = ent[:2].decode("ascii", errors="replace")
        paths.add(ent[3:].decode("utf-8", errors="replace"))
        if "R" in xy or "C" in xy:
            i += 1
    return paths


def get_git_head_and_dirty(repo_root: Path) -> tuple[str, set[str]]:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo_root, text=True).strip()
    out = subprocess.check_output(["git", "status", "--porcelain=v1", "-z", "-uall"], cwd=repo_root)
    return head, parse_porcelain_z(out)


def get_tracked_paths(repo_root: Path) -> set[str]:
    out = subprocess.check_output(["git", "ls-files", "-z"], cwd=repo_root)
    return {p.decode("utf-8", errors="replace") for p in out.split(b"\0") if p}


def load_dotenv(dotenv_path: Path) -> dict[str, str]:
    env = dict(os.environ)
    if not dotenv_path.is_file():
        return env
    for raw in dotenv_path.read_text(encoding="utf-8", errors="replace").splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        k, v = line.split("=", 1)
        key = k.strip()
        val = v.strip().strip('"').strip("'")
        if key and key not in env:
            env[key] = val
    return env


def model_family(model_id: str) -> str:
    return model_id.split("/", 1)[0].strip().lower()


def wave0_feeds_extraction(repo_rel: str) -> bool:
    """Wave 0 extraction is the exact ``WAVE0_PATHS`` set."""
    return repo_rel in WAVE0_PATHS


def archive_gate_admitted(run_completeness: object, stop_after: object) -> bool:
    """Archive moves only when both fields match exactly. A trailing space is a refusal."""
    return run_completeness == "FULL" and stop_after == "l4"


# The W-RUN schedule does not authorize an archive path. Completion is separate.
W_RUN_ARCHIVE_AUTHORIZED = False
W_RUN_ALLOWED_ARCHIVE: tuple[str, ...] = ()


def w_run_archive_authorized(path: str) -> bool:
    """True only when the W-RUN schedule names this exact path."""
    return W_RUN_ARCHIVE_AUTHORIZED and path in W_RUN_ALLOWED_ARCHIVE


def pick_different_family(avoid_model: str, pool: list[str]) -> str:
    avoid_fam = model_family(avoid_model)
    for m in pool:
        if model_family(m) != avoid_fam:
            return m
    raise RuntimeError(f"M-08 cross-family violation: no model in {pool} differs in family from {avoid_model!r}")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def derived_record_id(kind: str, statement: str, path: str) -> str:
    digest = sha256_bytes(f"{kind}|{statement}|{path}".encode("utf-8"))[:10]
    return f"{kind[:3].upper()}-{digest}"


RUNNER_VERSION = "v1.3"


def infer_modality(repo_rel: str) -> str:
    low = "/" + repo_rel.lower()
    name = Path(repo_rel).name.lower()
    if "/tests/" in low or name.startswith("test_") or name.endswith(("_test.rs", "_tests.rs")):
        return "test"
    if name.endswith((".py", ".rs", ".lean", ".toml", ".ts", ".js")):
        return "implementation"
    if any(t in low for t in ("/receipts/", "/runs/", "/evidence/")) or (
        "receipt" in name and name.endswith((".json", ".jsonl", ".log", ".txt"))
    ):
        return "receipt"
    return "design"


def infer_ancestry(repo_rel: str) -> str:
    if "/anomalon_main/" in repo_rel:
        return "anomalon_main"
    if repo_rel.startswith("experiments/anomalon/omega_engine_moscow/"):
        return "moscow"
    return "live_root"


def extract_json_object(raw_text: str) -> dict[str, Any]:
    text = raw_text.strip()
    if text.startswith("```"):
        text = re.sub(r"^```(?:json)?\s*", "", text, flags=re.I)
        text = re.sub(r"\s*```$", "", text)
    try:
        obj = json.loads(text)
        if isinstance(obj, dict):
            return obj
    except json.JSONDecodeError:
        pass
    start = text.find("{")
    end = text.rfind("}")
    if start != -1 and end > start:
        obj = json.loads(text[start : end + 1])
        if isinstance(obj, dict):
            return obj
    raise ValueError("Model reply did not contain a valid JSON object.")


def call_openrouter(
    api_key: str,
    model: str,
    system_prompt: str,
    user_prompt: str,
    temperature: float = 0.0,
    max_tokens: int = 8192,
    timeout_s: float = 240.0,
) -> tuple[dict[str, Any], str]:
    check_prompt_gates(system_prompt, user_prompt, max_tokens)
    payload: dict[str, Any] = {
        "model": model,
        "messages": [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": user_prompt},
        ],
        "temperature": temperature,
        "max_tokens": max_tokens,
        "response_format": {"type": "json_object"},
    }
    body = json.dumps(payload).encode("utf-8")
    headers = {
        "Authorization": f"Bearer {api_key}",
        "Content-Type": "application/json",
        "HTTP-Referer": "https://omega-codex.local",
        "X-Title": "omega-moscow-matryoshka-distill",
    }
    ctx = ssl.create_default_context()
    req = urllib.request.Request(OPENROUTER_URL, data=body, headers=headers, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=timeout_s, context=ctx) as resp:
            raw_json = json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        err_body = exc.read().decode("utf-8", errors="replace")
        if exc.code == 400 and "response_format" in err_body.lower():
            payload.pop("response_format", None)
            req2 = urllib.request.Request(
                OPENROUTER_URL,
                data=json.dumps(payload).encode("utf-8"),
                headers=headers,
                method="POST",
            )
            with urllib.request.urlopen(req2, timeout=timeout_s, context=ctx) as resp2:
                raw_json = json.loads(resp2.read().decode("utf-8"))
        else:
            raise RuntimeError(f"HTTP {exc.code} from {model}: {err_body[:400]}") from exc

    choices = raw_json.get("choices") or []
    if not choices:
        raise RuntimeError(f"Empty choices from {model}: {json.dumps(raw_json)[:300]}")
    msg = choices[0].get("message") or {}
    content = msg.get("content") or ""
    if not content.strip():
        fr = choices[0].get("finish_reason")
        usage = raw_json.get("usage") or {}
        has_reasoning = bool(msg.get("reasoning") or msg.get("reasoning_content"))
        raise RuntimeError(
            f"Empty content from {model} (finish_reason={fr!r}, has_reasoning={has_reasoning}, usage={json.dumps(usage)})"
        )
    return raw_json, content


def call_with_failover(
    api_key: str,
    models: list[str],
    start_idx: int,
    system_prompt: str,
    user_prompt: str,
    validator,
    temperature: float = 0.0,
    max_tokens: int = 8192,
):
    if not models:
        raise RuntimeError("call_with_failover: no models provided")
    n = len(models)
    errors: list[str] = []
    start_idx = int(start_idx or 0) % n
    for attempt in range(n * 2):
        m = models[(start_idx + attempt) % n]
        _auth = globals().get("authorize_model")
        if _auth is not None:
            _auth(m, True, globals().get("ALLOWED_PAID_MODELS", set()))
        else:
            if not str(m).endswith(":free") and str(m) not in globals().get("ALLOWED_PAID_MODELS", set()):
                raise PermissionError(f"R12: model {m!r} is not authorized")
        check_prompt_gates(system_prompt, user_prompt, max_tokens)
        try:
            _caller = globals().get("call_openrouter_checked")
            if _caller is not None:
                raw_resp, content = _caller(
                    api_key=api_key,
                    model=m,
                    system_prompt=system_prompt,
                    user_prompt=user_prompt,
                    temperature=temperature,
                    max_tokens=max_tokens,
                )
            else:
                raw_resp, content = call_openrouter(
                    api_key=api_key,
                    model=m,
                    system_prompt=system_prompt,
                    user_prompt=user_prompt,
                    temperature=temperature,
                    max_tokens=max_tokens,
                )
            parsed = extract_json_object(content)
            validator(parsed)
            return m, parsed, raw_resp, content
        except (BudgetObstruction, CalibrationLeak, PermissionError):
            raise
        except Exception as exc:
            errors.append(f"{m}: {exc}")
            time.sleep(min(4.0, 0.8 * (attempt + 1)))
    raise RuntimeError("All model attempts failed:\n  " + "\n  ".join(errors))


def extra_root_structure_name(repo_rel: str) -> str:
    norm = repo_rel.replace("\\", "/").strip("/")
    if norm == ".agents" or norm.startswith(".agents/"):
        return "live_agents"
    if norm.startswith("src/rust/omega_engine"):
        return "live_rust_woland"
    if norm.startswith("anomalon/omega_engine"):
        return "live_anomalon_omega_engine"
    return "live_" + norm.replace("/", "_")


def split_lines(text: str) -> list[str]:
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    return lines


def count_lines(raw: bytes) -> int:
    return raw.count(b"\n") + (1 if raw and not raw.endswith(b"\n") else 0)


def segment_ranges(raw: bytes, max_bytes: int) -> list[tuple[int, int]]:
    if max_bytes < 16:
        raise ValueError("segment size must be >= 16 bytes")
    n = len(raw)
    out: list[tuple[int, int]] = []
    s = 0
    while s < n:
        e = min(s + max_bytes, n)
        if e < n:
            nl = raw.rfind(b"\n", s, e)
            if nl >= s:
                e = nl + 1
            else:
                while e > s + 1 and (raw[e] & 0xC0) == 0x80:
                    e -= 1
        out.append((s, e))
        s = e
    return out


def format_numbered_text(text: str, start_line: int = 1) -> tuple[str, int]:
    lines = split_lines(text)
    numbered = "\n".join(f"{start_line + i:4d}: {ln.rstrip(chr(13))}" for i, ln in enumerate(lines))
    return numbered, len(lines)


def collect_corpus_candidates(
    repo_root: Path,
    moscow_root: Path,
    run_dir: Path,
    wave: str,
    structures: set[str],
    relations: set[str],
    extensions: set[str],
    extra_roots: list[str],
    max_file_bytes: int,
    snapshot_dirty: bool,
    lineage_map: dict[str, str] | None = None,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], list[dict[str, Any]], str]:
    git_head, dirty_paths = get_git_head_and_dirty(repo_root)
    tracked_paths = get_tracked_paths(repo_root)
    lineage_map = lineage_map or {}
    snap_dir = run_dir / "snapshots"
    tsv_path = moscow_root / "_omega_engine_files_sorted.tsv"
    with tsv_path.open("r", encoding="utf-8", newline="") as fh:
        moscow_rows = list(csv.DictReader(fh, delimiter="\t"))

    candidates: list[dict[str, Any]] = []
    manifest_rows: list[dict[str, Any]] = []
    exclusions: list[dict[str, Any]] = []
    seen_hashes: dict[str, tuple[str, str]] = {}
    seen_repo_paths: set[str] = set()

    def process_file(
        repo_rel: str,
        structure: str,
        relation: str,
        origin_root: str,
        prefix: str,
        retirement_candidate: bool,
    ) -> None:
        if repo_rel in seen_repo_paths:
            return
        seen_repo_paths.add(repo_rel)
        fpath = repo_root / repo_rel
        if not fpath.is_file():
            return
        ext = fpath.suffix.lower()
        if wave != "0" and extensions and ext not in extensions:
            return
        check_path = "/" + repo_rel.lower()
        if any(fp in repo_rel for fp in CALIBRATION_FORBIDDEN_PATHS):
            exclusions.append(
                {
                    "path": repo_rel,
                    "sha256": "",
                    "reason": "calibration_held_out",
                    "detail": "Excluded held-out manual consolidation baseline (M-01)",
                }
            )
            return
        if wave != "0" and any(frag in check_path for frag in SKIP_PATH_FRAGMENTS):
            exclusions.append(
                {
                    "path": repo_rel,
                    "sha256": "",
                    "reason": "skip_path_fragment",
                    "detail": "Excluded non-spec run/receipt/review/cache path",
                }
            )
            return
        raw_bytes = fpath.read_bytes()
        digest = sha256_bytes(raw_bytes)
        if b"\x00" in raw_bytes[:4096]:
            exclusions.append(
                {
                    "path": repo_rel,
                    "sha256": digest,
                    "reason": "binary_file",
                    "detail": "NUL byte detected in file header",
                }
            )
            return
        ancestry = infer_ancestry(repo_rel)
        if digest in seen_hashes:
            kept_path, kept_anc = seen_hashes[digest]
            exclusions.append(
                {
                    "path": repo_rel,
                    "sha256": digest,
                    "reason": "duplicate_sha256",
                    "origin_root": origin_root,
                    "ancestry": ancestry,
                    "lineage_id": lineage_map.get(repo_rel, ""),
                    "retained_path": kept_path,
                    "retained_ancestry": kept_anc,
                    "detail": f"Byte-identical to {kept_path} (ancestry={kept_anc})",
                }
            )
            return
        seen_hashes[digest] = (repo_rel, ancestry)

        is_dirty = repo_rel in dirty_paths or repo_rel not in tracked_paths
        snapshot_rel = ""
        if snapshot_dirty and is_dirty:
            snap_dir.mkdir(parents=True, exist_ok=True)
            snap_file = snap_dir / f"{digest[:12]}_{fpath.name}"
            if not snap_file.exists():
                shutil.copy2(fpath, snap_file)
            snapshot_rel = snap_file.relative_to(run_dir).as_posix()

        modality = infer_modality(repo_rel)
        ranges = segment_ranges(raw_bytes, max_file_bytes)
        rebuilt = sha256_bytes(b"".join(raw_bytes[s:e] for s, e in ranges))
        if rebuilt != digest:
            raise RuntimeError(f"R01 segment reconstruction mismatch for {repo_rel}")
        full_line_count = count_lines(raw_bytes)
        segments: list[dict[str, Any]] = []
        seg_texts: list[str] = []
        for idx, (s, e) in enumerate(ranges, start=1):
            line_start = raw_bytes.count(b"\n", 0, s) + 1
            numbered_text, shown = format_numbered_text(raw_bytes[s:e].decode("utf-8", errors="replace"), line_start)
            segments.append(
                {
                    "index": idx,
                    "byte_start": s,
                    "byte_end": e,
                    "line_start": line_start,
                    "line_end": line_start + max(shown, 1) - 1,
                    "continues_line": bool(s > 0 and raw_bytes[s - 1 : s] != b"\n"),
                }
            )
            seg_texts.append(numbered_text)

        manifest_rows.append(
            {
                "path": repo_rel,
                "structure": structure,
                "relation": relation,
                "modality": modality,
                "origin_root": origin_root,
                "ancestry": ancestry,
                "lineage_id": lineage_map.get(repo_rel, ""),
                "git_head": git_head,
                "dirty_in_worktree": is_dirty,
                "snapshot_rel": snapshot_rel,
                "origin_is_extra_root": retirement_candidate,
                "sha256": digest,
                "bytes": len(raw_bytes),
                "total_lines": full_line_count,
                "shown_lines": full_line_count,
                "truncated": False,
                "segments": segments,
                "reconstructed_sha256": rebuilt,
            }
        )
        for seg, numbered_text in zip(segments, seg_texts):
            candidates.append(
                {
                    "path": repo_rel,
                    "structure": structure,
                    "relation": relation,
                    "modality": modality,
                    "origin_root": origin_root,
                    "ancestry": ancestry,
                    "prefix": prefix,
                    "sha256": digest,
                    "bytes": len(raw_bytes),
                    "total_lines": full_line_count,
                    "truncated": False,
                    "seg_index": seg["index"],
                    "seg_count": len(segments),
                    "byte_start": seg["byte_start"],
                    "byte_end": seg["byte_end"],
                    "line_start": seg["line_start"],
                    "line_end": seg["line_end"],
                    "continues_line": seg["continues_line"],
                    "est_tokens": max(1, len(numbered_text) // 4 + 55),
                    "numbered_text": numbered_text,
                }
            )

    for r in moscow_rows:
        st = r["structure"]
        rl = r["relation"]
        loc = r["location"]
        nm = r["name"]
        moscow_rel = f"{loc}/{nm}" if loc else nm
        repo_rel = f"experiments/anomalon/omega_engine_moscow/{moscow_rel}"
        if wave == "0":
            if not wave0_feeds_extraction(repo_rel):
                presented = repo_rel.strip()
                if presented and presented.endswith(".md") and (repo_root / repo_rel).is_file():
                    exclusions.append(
                        {
                            "path": repo_rel,
                            "sha256": "",
                            "reason": "wave0_admission",
                            "detail": "Presented path is outside the Wave 0 admission set",
                        }
                    )
                continue
        else:
            if structures and st not in structures:
                continue
            if relations and rl not in relations:
                continue
        parts = loc.split("/") if loc else ["<root>"]
        prefix = "/".join(parts[:2])
        process_file(
            repo_rel=repo_rel,
            structure=st,
            relation=rl,
            origin_root="experiments/anomalon/omega_engine_moscow",
            prefix=prefix,
            retirement_candidate=False,
        )

    if wave == "0" and extra_roots:
        raise ValueError(f"M-01: extra_roots is forbidden on sealed Wave 0: {extra_roots}")
    for er in extra_roots:
        er_norm = er.replace("\\", "/").strip("/")
        er_path = repo_root / er_norm
        if not er_path.is_dir():
            raise FileNotFoundError(f"M-02: extra root missing on disk: {er_norm}")
        st = extra_root_structure_name(er_norm)
        for dp, dn, fn in os.walk(er_path):
            dn[:] = sorted(d for d in dn if d not in SKIP_DIR_NAMES)
            dp_path = Path(dp)
            for f in sorted(fn):
                fpath = dp_path / f
                repo_rel = fpath.relative_to(repo_root).as_posix()
                rel_within = fpath.relative_to(er_path).as_posix()
                parts = rel_within.split("/")
                prefix = parts[0] if len(parts) > 1 else "<root>"
                process_file(
                    repo_rel=repo_rel,
                    structure=st,
                    relation="extra_root",
                    origin_root=er_norm,
                    prefix=prefix,
                    retirement_candidate=True,
                )

    return candidates, manifest_rows, exclusions, git_head


def pack_batches(candidates: list[dict[str, Any]], max_batch_tokens: int) -> list[dict[str, Any]]:
    grouped: dict[tuple[str, str], list[dict[str, Any]]] = collections.defaultdict(list)
    for c in candidates:
        grouped[(c["structure"], c["prefix"])].append(c)

    batches: list[dict[str, Any]] = []
    batch_num = 0
    for (st, prefix), items in sorted(grouped.items()):
        items.sort(key=lambda x: (x["path"], x["seg_index"]))
        cur: list[dict[str, Any]] = []
        cur_tok = 0
        for it in items:
            if cur and cur_tok + it["est_tokens"] > max_batch_tokens:
                batch_num += 1
                batches.append(_finalize_batch(batch_num, st, prefix, cur))
                cur = []
                cur_tok = 0
            cur.append(it)
            cur_tok += it["est_tokens"]
        if cur:
            batch_num += 1
            batches.append(_finalize_batch(batch_num, st, prefix, cur))
    return batches


def _finalize_batch(num: int, st: str, prefix: str, items: list[dict[str, Any]]) -> dict[str, Any]:
    bid = f"B{num:04d}"
    h = hashlib.sha256()
    for it in items:
        h.update(f"{it['path']}#{it['seg_index']}:{it['sha256']}\n".encode("utf-8"))
    return {
        "batch_id": bid,
        "structure": st,
        "prefix": prefix,
        "file_count": len(items),
        "est_tokens": sum(it["est_tokens"] for it in items),
        "input_sha256": h.hexdigest(),
        "items": items,
    }


def write_l0_artifacts(
    run_dir: Path,
    batches: list[dict[str, Any]],
    manifest_rows: list[dict[str, Any]],
    exclusions: list[dict[str, Any]],
) -> None:
    dist_dir = run_dir / "distillation"
    run_dir.mkdir(parents=True, exist_ok=True)
    dist_dir.mkdir(parents=True, exist_ok=True)

    with (run_dir / "batches.tsv").open("w", encoding="utf-8", newline="\n") as fh:
        fh.write("batch_id\tstructure\tprefix\tfile_count\test_tokens\tinput_sha256\n")
        for b in batches:
            fh.write(
                f"{b['batch_id']}\t{b['structure']}\t{b['prefix']}\t"
                f"{b['file_count']}\t{b['est_tokens']}\t{b['input_sha256']}\n"
            )

    manifest = [
        {
            "batch_id": b["batch_id"],
            "structure": b["structure"],
            "prefix": b["prefix"],
            "file_count": b["file_count"],
            "est_tokens": b["est_tokens"],
            "input_sha256": b["input_sha256"],
            "files": [
                {
                    "path": it["path"],
                    "modality": it["modality"],
                    "sha256": it["sha256"],
                    "bytes": it["bytes"],
                    "total_lines": it["total_lines"],
                    "truncated": it["truncated"],
                    "seg_index": it["seg_index"],
                    "seg_count": it["seg_count"],
                    "byte_range": [it["byte_start"], it["byte_end"]],
                }
                for it in b["items"]
            ],
        }
        for b in batches
    ]
    (run_dir / "batch_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    (dist_dir / "source_manifest.json").write_text(
        json.dumps(manifest_rows, indent=2) + "\n", encoding="utf-8"
    )
    (dist_dir / "exclusions.json").write_text(
        json.dumps(exclusions, indent=2) + "\n", encoding="utf-8"
    )


L1_SYSTEM = """You are Layer 1 (Atomic Extraction) of a Matryoshka-doll excavation pipeline.
Objective: recover existing mathematical definitions, invariants, operations, fences, obstructions, negative controls, design decisions, and open questions from the attached line-numbered files. Do NOT invent new architecture.
Rules:
1. Output ONLY valid JSON matching the requested schema.
2. Every extracted record MUST cite at least one source in `sources`: {"path": exact_path, "sha256": file_sha256, "lines": [start_line, end_line]}.
3. Set `modality` honestly per record: "design" (prose/spec intent), "implementation" (actual code behavior), "test" (what a test checks), or "receipt" (recorded run output). NEVER collapse intended design with implemented code or test checks.
4. Allowed `kind`: primitive, definition, law, invariant, operation, obstruction, fence, negative_control, design_decision, open_question.
5. Allowed `status`: RECOVERED, CORROBORATED, FORMALIZED, VERIFIED, CONTESTED, SUPERSEDED, UNRESOLVED. Do NOT assign VERIFIED unless `evidence` cites an actual verification receipt/test in this batch.
6. Record filtered boilerplate, promotional hype, or stale paths in `slop_exclusions` with exact `path` and `lines`."""


def l1_user_prompt(batch: dict[str, Any]) -> str:
    schema = {
        "batch_id": batch["batch_id"],
        "structure": batch["structure"],
        "records": [
            {
                "id": "derived-or-blank",
                "kind": "definition",
                "modality": "design",
                "statement": "<=35 words",
                "scope": "declared terms or domain",
                "assumptions": [],
                "dependencies": [],
                "sources": [{"path": "exact repo-relative path", "sha256": "file sha256", "lines": [1, 20]}],
                "evidence": [],
                "counterexamples": [],
                "status": ["RECOVERED"],
                "residual": [],
            }
        ],
        "contradictions": [{"statement": "<=30 words", "paths": ["p1", "p2"]}],
        "slop_exclusions": [{"path": "exact path", "lines": [1, 10], "kind": "boilerplate|hype|stale_path|superseded", "note": "<=20 words"}],
    }
    parts = [
        f"BATCH: {batch['batch_id']} | STRUCTURE: {batch['structure']} | PREFIX: {batch['prefix']}",
        f"INPUT_SHA256: {batch['input_sha256']} | FILES: {batch['file_count']}",
        "",
        "Return ONLY JSON matching:",
        json.dumps(schema, indent=2),
        "",
        "ATTACHED LINE-NUMBERED FILES:",
    ]
    for it in batch["items"]:
        seg_tag = (
            f" segment={it['seg_index']}/{it['seg_count']} bytes={it['byte_start']}-{it['byte_end']}"
            f" lines={it['line_start']}-{it['line_end']} total_lines={it['total_lines']}"
            + (" continues_previous_line" if it["continues_line"] else "")
        )
        parts.append(
            f"\n===== FILE: {it['path']} | modality={it['modality']} | ancestry={it['ancestry']} | sha256={it['sha256']}{seg_tag} ====="
        )
        parts.append(it["numbered_text"])
    return "\n".join(parts)


class PinnedLoader:
    """Reads manifest-pinned content: disk bytes or the run snapshot, only when sha256 matches."""

    def __init__(self, repo_root: Path, run_dir: Path | None, manifest_by_path: dict[str, dict[str, Any]]):
        self.repo_root = repo_root
        self.run_dir = run_dir
        self.manifest = manifest_by_path
        self._cache: dict[str, list[str] | None] = {}

    def lines(self, path: str) -> list[str] | None:
        if path in self._cache:
            return self._cache[path]
        meta = self.manifest.get(path)
        result: list[str] | None = None
        if meta:
            cands = [self.repo_root / path]
            if meta.get("snapshot_rel") and self.run_dir is not None:
                cands.append(self.run_dir / meta["snapshot_rel"])
            for c in cands:
                try:
                    data = c.read_bytes()
                except OSError:
                    continue
                if sha256_bytes(data) == meta["sha256"]:
                    result = split_lines(data.decode("utf-8", errors="replace"))
                    break
        self._cache[path] = result
        return result


def _is_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def validate_source(src: Any, manifest_by_path: dict[str, dict[str, Any]]) -> str:
    """R04 deterministic citation integrity. Returns '' when intact, else a defect code."""
    if not isinstance(src, dict):
        return "not_object"
    p = str(src.get("path", "")).strip()
    meta = manifest_by_path.get(p)
    if meta is None:
        return f"unknown_path:{p}"
    if src.get("sha256") != meta["sha256"]:
        return f"sha_mismatch:{p}"
    span = src.get("lines")
    if not isinstance(span, (list, tuple)) or len(span) != 2 or not all(_is_int(x) for x in span):
        return f"malformed_span:{p}"
    s_ln, e_ln = span
    if s_ln < 1 or e_ln < s_ln or e_ln > meta["total_lines"]:
        return f"out_of_range:{p}:{s_ln}-{e_ln}/{meta['total_lines']}"
    return ""


UNPROMOTED_STATUSES = {"VERIFIED", "CORROBORATED", "FORMALIZED", "RECOVERED"}


def apply_citation_gate(
    items: list[dict[str, Any]],
    manifest_by_path: dict[str, dict[str, Any]],
    valid_parent_ids: set[str] | None = None,
) -> list[tuple[Any, list[str]]]:
    """Demote (never drop) any item whose citations or lineage fail deterministic checks."""
    flagged: list[tuple[Any, list[str]]] = []
    for it in items:
        defects: list[str] = []
        srcs = it.get("sources")
        if not isinstance(srcs, list) or not srcs:
            defects.append("no_sources")
        else:
            for i, s in enumerate(srcs):
                d = validate_source(s, manifest_by_path)
                if d:
                    defects.append(f"source[{i}]:{d}")
        if valid_parent_ids is not None:
            pids = it.get("parent_ids") or []
            if not pids or any(p not in valid_parent_ids for p in pids):
                defects.append("parent_ids_unresolved")
        if defects:
            st = [s for s in (it.get("status") or []) if s not in UNPROMOTED_STATUSES]
            if "UNRESOLVED" not in st:
                st.append("UNRESOLVED")
            it["status"] = st
            it["citation_defects"] = defects
            res = it.setdefault("residual", [])
            tag = "R04: citation integrity defects: " + "; ".join(defects)
            if tag not in res:
                res.append(tag)
            flagged.append((it.get("id"), defects))
        else:
            it.pop("citation_defects", None)
    return flagged


def evidence_admissible(
    ev: Any,
    rec: dict[str, Any],
    manifest_by_path: dict[str, dict[str, Any]] | None,
    loader: PinnedLoader | None,
) -> tuple[bool, str]:
    """R02: a structured, pinned, executed-PASS receipt bound to the claim and a source revision."""
    if not isinstance(ev, dict) or not manifest_by_path or loader is None:
        return False, "evidence_not_structured_receipt"
    p = str(ev.get("receipt", "")).strip()
    meta = manifest_by_path.get(p)
    if meta is None:
        return False, "receipt_not_in_manifest"
    if meta.get("modality") != "receipt" or p.lower().endswith(".md"):
        return False, "not_receipt_modality"
    defect = validate_source({"path": p, "sha256": ev.get("sha256"), "lines": ev.get("lines")}, manifest_by_path)
    if defect:
        return False, defect.split(":")[0]
    proc = str(ev.get("procedure", "")).strip()
    if not proc or proc.lower() in {"never_run", "none", "example", "demo", "fabricated"}:
        return False, "untrusted_procedure"
    if str(ev.get("outcome", "")).upper() != "PASS":
        return False, "outcome_not_pass"
    revision = str(ev.get("source_revision", "")).strip()
    if not revision:
        return False, "no_source_revision"
    lines = loader.lines(p)
    if lines is None:
        return False, "receipt_content_unpinned"
    s_ln, e_ln = ev["lines"]
    text = "\n".join(lines[s_ln - 1 : e_ln])
    if "example only" in text.lower() or FAIL_RE.search(text) or not PASS_RE.search(text):
        return False, "receipt_text_not_pass"
    if revision not in text:
        return False, "revision_not_in_receipt"
    names = {Path(str(s.get("path", ""))).name for s in rec.get("sources", []) if isinstance(s, dict)}
    names.add(str(rec.get("id", "")))
    names.discard("")
    if not any(n in text for n in names):
        return False, "receipt_not_bound_to_claim"
    return True, ""


def corroboration_established(srcs: list[Any], manifest_by_path: dict[str, dict[str, Any]] | None) -> bool:
    """R03: needs >=2 distinct declared lineage ids; distinct hashes/paths alone are not independence."""
    if not manifest_by_path:
        return False
    lineages: set[str] = set()
    for s in srcs:
        if isinstance(s, dict):
            meta = manifest_by_path.get(str(s.get("path", "")).strip())
            if meta and meta.get("lineage_id"):
                lineages.add(meta["lineage_id"])
    return len(lineages) >= 2


def enforce_m03_and_normalize_records(
    obj: dict[str, Any],
    manifest_by_path: dict[str, dict[str, Any]] | None = None,
    default_parent_ids: list[str] | None = None,
    loader: PinnedLoader | None = None,
) -> dict[str, Any]:
    records = obj.get("records") or []
    cleaned = []
    for rec in records:
        if not isinstance(rec, dict):
            raise ValueError("non-object record")
        kind = str(rec.get("kind", "invariant")).lower().strip()
        if kind not in ALLOWED_KINDS:
            kind = "invariant"
        stmt = str(rec.get("statement", "")).strip()
        srcs = rec.get("sources") or []
        first_path = srcs[0].get("path", "") if srcs and isinstance(srcs[0], dict) else ""
        rec_id = str(rec.get("id") or "").strip()
        if not rec_id or rec_id in ("derived-or-blank", "optional-or-derived"):
            rec_id = derived_record_id(kind, stmt, first_path)

        modality = str(rec.get("modality", "")).lower().strip()
        if modality not in ALLOWED_MODALITIES:
            if manifest_by_path and first_path in manifest_by_path:
                modality = manifest_by_path[first_path]["modality"]
            else:
                modality = "design"

        evidence = list(rec.get("evidence") or [])
        statuses = [str(s).upper() for s in (rec.get("status") or ["RECOVERED"]) if str(s).upper() in ALLOWED_STATUSES]
        if not statuses:
            statuses = ["RECOVERED"]
        residual = list(rec.get("residual") or [])

        if "VERIFIED" in statuses:
            reasons: list[str] = []
            admitted = False
            for ev in evidence:
                good, why = evidence_admissible(ev, {"id": rec_id, "sources": srcs}, manifest_by_path, loader)
                if good:
                    admitted = True
                    break
                reasons.append(why)
            if not admitted:
                statuses = [s for s in statuses if s != "VERIFIED"] or ["RECOVERED"]
                residual.append(
                    "R02: VERIFIED withheld; unresolved verification obligation ("
                    + (", ".join(sorted(set(reasons))) or "no_evidence")
                    + ")"
                )
        if "CORROBORATED" in statuses and not corroboration_established(srcs, manifest_by_path):
            statuses = [s for s in statuses if s != "CORROBORATED"] or ["RECOVERED"]
            residual.append("R03: CORROBORATED withheld; independent lineage not established")

        parent_ids = list(rec.get("parent_ids") or default_parent_ids or [])
        cleaned_rec = {
            "id": rec_id,
            "kind": kind,
            "modality": modality,
            "statement": stmt,
            "scope": str(rec.get("scope", "")),
            "assumptions": list(rec.get("assumptions") or []),
            "dependencies": list(rec.get("dependencies") or []),
            "sources": srcs,
            "evidence": evidence,
            "counterexamples": list(rec.get("counterexamples") or []),
            "status": statuses,
            "residual": residual,
            "parent_ids": parent_ids,
        }
        if rec.get("citation_defects"):
            cleaned_rec["citation_defects"] = list(rec["citation_defects"])
        cleaned.append(cleaned_rec)
    obj["records"] = cleaned
    obj.setdefault("contradictions", [])
    obj.setdefault("slop_exclusions", [])
    return obj


def validate_l1(obj: dict[str, Any]) -> None:
    if "records" not in obj or not isinstance(obj["records"], list):
        raise ValueError("L1 missing list field 'records'")
    if any(not isinstance(r, dict) for r in obj["records"]):
        raise ValueError("L1 contains a non-object record")


L2_SYSTEM = """You are Layer 2 (Middle Doll) consolidating Layer 1 atomic records for ONE structure.
Rules:
1. Output ONLY valid JSON.
2. Merge equivalent claims ONLY within the same `modality` (never merge `design` intent with `implementation` or `test` behavior). Preserve ALL distinct `sources`, `lines`, `counterexamples`, `assumptions`, and populate `parent_ids` with EVERY incoming record ID that contributed to each output record!
3. Assign non-exclusive `status` tags from: RECOVERED, CORROBORATED, FORMALIZED, VERIFIED, CONTESTED, SUPERSEDED, UNRESOLVED.
   - Use CORROBORATED only when supported by >=2 independent source files/ancestries.
   - M-03: NEVER add VERIFIED unless an incoming record has non-empty `evidence`.
4. M-05 accounting: EVERY incoming record ID must appear in either `parent_ids` of a `records[]` entry (retained/merged/contested) OR in `fold_excluded` with an explicit `id` and `reason`."""


def l2_user_prompt(structure: str, l1_chunks: list[dict[str, Any]], incoming_ids: list[str]) -> str:
    return (
        f"STRUCTURE: {structure}\n"
        f"INCOMING_RECORD_IDS ({len(incoming_ids)}): {json.dumps(incoming_ids)}\n\n"
        "Return ONLY JSON with keys:\n"
        '{"structure": "...", "records": [<atomic records with parent_ids>], '
        '"fold_excluded": [{"id": "incoming_id", "reason": "..."}], '
        '"contradictions": [{"statement": "...", "paths": []}], '
        '"slop_exclusions": [{"path": "...", "lines": [1,2], "kind": "...", "note": "..."}]}\n\n'
        "INPUT L1/SUB-FOLD DATA:\n"
        + json.dumps(l1_chunks, indent=1)
    )


def validate_l2(obj: dict[str, Any]) -> None:
    if "records" not in obj or not isinstance(obj["records"], list):
        raise ValueError("L2 missing list field 'records'")
    if any(not isinstance(r, dict) for r in obj["records"]):
        raise ValueError("L2 contains a non-object record")
    if not isinstance(obj.setdefault("fold_excluded", []), list):
        raise ValueError("L2 fold_excluded must be a list")


def compute_fold_receipt(
    layer: str,
    structure: str,
    fold_id: str,
    incoming_records: list[dict[str, Any]],
    out_obj: dict[str, Any],
) -> dict[str, Any]:
    """R05: every incoming occurrence gets exactly one of K/M/C/E; anything else is a defect."""
    in_ids = [r["id"] for r in incoming_records if r.get("id")]
    in_set = set(in_ids)
    dup_in = sorted(i for i, c in collections.Counter(in_ids).items() if c > 1)
    disp: dict[str, list[str]] = collections.defaultdict(list)
    foreign: list[str] = []
    orphans: list[str] = []
    for rec in out_obj.get("records", []):
        pids = [p for p in (rec.get("parent_ids") or [])]
        if not pids:
            orphans.append(str(rec.get("id")))
            continue
        known = sorted({p for p in pids if p in in_set})
        foreign.extend(p for p in pids if p not in in_set)
        tag = "C" if "CONTESTED" in rec.get("status", []) else ("M" if len(known) > 1 else "K")
        for p in known:
            disp[p].append(tag)
    bad_exclusions: list[str] = []
    for ex in out_obj.get("fold_excluded", []):
        if not isinstance(ex, dict):
            bad_exclusions.append(repr(ex)[:40])
        elif ex.get("id") not in in_set:
            foreign.append(str(ex.get("id")))
        elif not str(ex.get("reason", "")).strip():
            bad_exclusions.append(str(ex.get("id")))
        else:
            disp[ex["id"]].append("E")
    by_tag = lambda t: sorted({i for i, d in disp.items() if d == [t]})  # noqa: E731
    unaccounted = [i for i in dict.fromkeys(in_ids) if i not in disp]
    multi = sorted(i for i, d in disp.items() if len(d) > 1)
    conserved = not (unaccounted or multi or foreign or dup_in)
    lineage_valid = not (orphans or foreign)
    return {
        "layer": layer,
        "structure": structure,
        "fold_id": fold_id,
        "incoming_count": len(in_ids),
        "retained_K": by_tag("K"),
        "merged_M": by_tag("M"),
        "contested_C": by_tag("C"),
        "excluded_E": by_tag("E"),
        "unaccounted_ids": unaccounted,
        "multi_disposition_ids": multi,
        "foreign_parent_ids": sorted(set(foreign)),
        "duplicate_incoming_ids": dup_in,
        "orphan_output_ids": orphans,
        "invalid_exclusions": bad_exclusions,
        "carried_forward_ids": [],
        "partition_valid": conserved,
        "lineage_valid": lineage_valid,
        "has_unresolved_debt": bool(unaccounted or orphans),
        "complete": conserved and lineage_valid,
    }


def conserve_fold(incoming_records: list[dict[str, Any]], out_obj: dict[str, Any]) -> list[str]:
    """Reject non-partition folds; carry unaccounted records forward as UNRESOLVED (never silent loss)."""
    rc = compute_fold_receipt("", "", "", incoming_records, out_obj)
    if rc["multi_disposition_ids"] or rc["foreign_parent_ids"] or rc["duplicate_incoming_ids"]:
        raise FoldRejected(
            "R05 fold rejected: multi=%s foreign=%s dup_in=%s"
            % (rc["multi_disposition_ids"][:5], rc["foreign_parent_ids"][:5], rc["duplicate_incoming_ids"][:5])
        )
    by_id = {r["id"]: r for r in incoming_records if r.get("id")}
    out_obj["fold_excluded"] = [
        ex
        for ex in out_obj.get("fold_excluded", [])
        if isinstance(ex, dict) and ex.get("id") in by_id and str(ex.get("reason", "")).strip()
    ]
    for ex in out_obj["fold_excluded"]:
        ex["record"] = copy.deepcopy(by_id[ex["id"]])
    rc = compute_fold_receipt("", "", "", incoming_records, out_obj)
    carried: list[str] = []
    for i in rc["unaccounted_ids"]:
        c = copy.deepcopy(by_id[i])
        c["status"] = ["UNRESOLVED"] + (["CONTESTED"] if "CONTESTED" in c.get("status", []) else [])
        c.setdefault("residual", []).append("R05: unaccounted in fold; carried forward unresolved")
        c["parent_ids"] = [i]
        out_obj.setdefault("records", []).append(c)
        carried.append(i)
    return carried


def make_fold_validator(incoming_records: list[dict[str, Any]], ctx: dict[str, Any], structural: Any) -> Any:
    by_id = {r["id"]: r for r in incoming_records if r.get("id")}

    def validator(obj: dict[str, Any]) -> None:
        structural(obj)
        enforce_m03_and_normalize_records(obj, ctx["manifest"], None, ctx["loader"])
        apply_citation_gate(obj["records"], ctx["manifest"])
        for rec in obj["records"]:
            pids = rec.get("parent_ids") or []
            if not pids:
                rec["status"] = [s for s in rec["status"] if s not in UNPROMOTED_STATUSES] + ["UNRESOLVED"]
                rec["residual"].append("R05: output record has no parent_ids lineage")
            elif len(pids) > 1:
                parents = [by_id[p] for p in pids if p in by_id]
                mods = {p.get("modality") for p in parents}
                if len(mods) > 1 or (mods and rec.get("modality") not in mods):
                    raise FoldRejected(f"M-07 mixed-modality merge rejected for {rec.get('id')}: {sorted(mods)} -> {rec.get('modality')}")
                out_paths = {s.get("path") for s in rec.get("sources", []) if isinstance(s, dict)}
                for p in parents:
                    p_paths = {s.get("path") for s in p.get("sources", []) if isinstance(s, dict)}
                    if p_paths and not p_paths.issubset(out_paths):
                        raise FoldRejected(f"M-07 merged record {rec.get('id')} dropped parent {p.get('id')} sources: {sorted(p_paths - out_paths)}")
        rc = compute_fold_receipt("", "", "", incoming_records, obj)
        if rc["multi_disposition_ids"] or rc["foreign_parent_ids"] or rc["duplicate_incoming_ids"]:
            raise FoldRejected(f"R05 fold rejected: {json.dumps({k: rc[k] for k in ('multi_disposition_ids', 'foreign_parent_ids', 'duplicate_incoming_ids')})[:300]}")

    return validator


def finalize_fold_receipt(
    layer: str, structure: str, fold_id: str, incoming: list[dict[str, Any]], out_obj: dict[str, Any]
) -> dict[str, Any]:
    pre = compute_fold_receipt(layer, structure, fold_id, incoming, out_obj)
    carried = conserve_fold(incoming, out_obj)
    rc = compute_fold_receipt(layer, structure, fold_id, incoming, out_obj)
    rc["unaccounted_ids"] = pre["unaccounted_ids"]
    rc["carried_forward_ids"] = carried
    rc["has_unresolved_debt"] = bool(pre["unaccounted_ids"] or rc["orphan_output_ids"])
    return rc


def gather_l0_descent_excerpts(
    repo_root: Path,
    records: list[dict[str, Any]],
    manifest_by_path: dict[str, dict[str, Any]],
    loader: PinnedLoader | None = None,
    clip_lines: int = 60,
) -> tuple[list[str], list[dict[str, Any]]]:
    """Validate EVERY citation; return pinned excerpts for all valid ones (grouping is separate)."""
    loader = loader or PinnedLoader(repo_root, None, manifest_by_path)
    bad_refs: list[str] = []
    excerpts: list[dict[str, Any]] = []
    seen: set[tuple[str, int, int]] = set()
    for rec in records:
        srcs = rec.get("sources")
        if not isinstance(srcs, list) or not srcs:
            bad_refs.append(f"{rec.get('id')}: no_sources")
            continue
        for src in srcs:
            d = validate_source(src, manifest_by_path)
            if d:
                bad_refs.append(f"{rec.get('id')}: {d}")
                continue
            p = src["path"].strip()
            s_ln, e_ln = src["lines"]
            lines = loader.lines(p)
            if lines is None:
                bad_refs.append(f"{rec.get('id')}: content_not_pinned:{p}")
                continue
            e_eff = min(e_ln, s_ln + clip_lines - 1)
            key = (p, s_ln, e_eff)
            if key in seen:
                continue
            seen.add(key)
            snippet = "\n".join(f"{ln}: {lines[ln - 1]}" for ln in range(s_ln, min(e_eff, len(lines)) + 1))
            excerpts.append({"path": p, "lines": [s_ln, e_eff], "clipped": e_eff < e_ln, "excerpt": snippet})
    return bad_refs, excerpts


def select_excerpt_group(excerpts: list[dict[str, Any]], token_budget: int) -> tuple[list[dict[str, Any]], int]:
    if token_budget <= 0:
        return [], len(excerpts)
    group: list[dict[str, Any]] = []
    for ex in excerpts:
        cand = group + [ex]
        if estimate_tokens(json.dumps(cand, indent=1)) > token_budget:
            continue
        group = cand
    return group, len(excerpts) - len(group)


L3_SYSTEM = """You are Layer 3 (Cross-Family Adversarial Auditor with L0 Descent).
You audit a Layer 2 fold using a DIFFERENT model family AND verified original L0 source excerpts retrieved from disk.
Rules:
1. Output ONLY valid JSON with the L2 fields (`structure`, `records`, `fold_excluded`, `contradictions`, `slop_exclusions`) PLUS `audit_flags` (list of strings).
2. Set `parent_ids` on each output record to the incoming L2 record ID(s) it audits (M-05 accounting).
3. Demote to `UNRESOLVED` any claim whose `sources` appear in `DETERMINISTIC_REF_ERRORS`.
4. Check `L0_SOURCE_EXCERPTS`: flag hype, ungrounded `VERIFIED` tags (M-03), modality conflation (M-07), or erased contradictions."""


def l3_user_prompt(
    structure: str,
    l2_obj: dict[str, Any],
    bad_refs: list[str],
    excerpts: list[dict[str, Any]],
) -> str:
    return (
        f"STRUCTURE: {structure}\n"
        f"DETERMINISTIC_REF_ERRORS: {json.dumps(bad_refs)}\n\n"
        "L0_SOURCE_EXCERPTS (retrieved directly from disk):\n"
        + json.dumps(excerpts, indent=1)
        + "\n\nL2 DOSSIER TO AUDIT:\n"
        + json.dumps(l2_obj, indent=1)
    )


def validate_l3(obj: dict[str, Any]) -> None:
    validate_l2(obj)
    if "audit_flags" not in obj or not isinstance(obj["audit_flags"], list):
        raise ValueError("L3 missing list field 'audit_flags'")


L4_SYSTEM = """You are Layer 4 (Inner Doll) recovering the minimum faithful design description across all audited structures.
Rules:
1. Output ONLY valid JSON.
2. Excavation over reconstruction: do NOT invent new architecture or discard unique constructions merely because they appear once.
3. Use `L0_DESCENT_EXCERPTS` and `L3_AUDITED_DOSSIERS` to preserve exact definitions, modalities (design vs implementation vs test vs receipt), negative controls, contradictions, and open decisions."""


def l4_user_prompt(l3_map: dict[str, dict[str, Any]], l4_excerpts: list[dict[str, Any]]) -> str:
    schema = {
        "core_invariants": [
            {
                "id": "CORE-01",
                "kind": "invariant",
                "modality": "design",
                "statement": "<=35 words",
                "structures": ["s1"],
                "parent_ids": ["L3 record IDs"],
                "sources": [{"path": "p1", "sha256": "file sha256", "lines": [1, 10]}],
                "status": ["RECOVERED"],
                "falsifier": "<=20 words or empty for definitions",
            }
        ],
        "high_value_mechanisms": [{"name": "short name", "modality": "implementation", "summary": "<=30 words", "paths": ["p1"]}],
        "cross_structure_contradictions": [{"statement": "<=30 words", "paths": ["p1", "p2"]}],
        "open_decisions": ["<=25 words"],
    }
    return (
        "Return ONLY JSON matching:\n"
        + json.dumps(schema, indent=2)
        + "\n\nL0_DESCENT_EXCERPTS (for contested/core records):\n"
        + json.dumps(l4_excerpts, indent=1)
        + "\n\nAUDITED L3 STRUCTURE DOSSIERS:\n"
        + json.dumps(l3_map, indent=1)
    )


def validate_l4(obj: dict[str, Any]) -> None:
    if not isinstance(obj, dict):
        raise ValueError("L4 output must be an object")
    if "core_invariants" not in obj or not isinstance(obj["core_invariants"], list):
        raise ValueError("L4 missing list field 'core_invariants'")
    if any(not isinstance(r, dict) for r in obj["core_invariants"]):
        raise ValueError("L4 core_invariants contains a non-object")
    for inv in obj["core_invariants"]:
        sts = inv.get("status") or []
        if isinstance(sts, list) and any(str(s).upper() in ("VERIFIED", "CORROBORATED") for s in sts):
            inv["status"] = [s for s in sts if str(s).upper() not in ("VERIFIED", "CORROBORATED")]
            res = inv.get("residual")
            if not isinstance(res, list):
                res = list(res) if isinstance(res, (list, tuple)) else []
                inv["residual"] = res
            if not any("R11" in str(x) for x in res):
                res.append("R11: VERIFIED/CORROBORATED not permitted for L4 core_invariants")
    for key in ("high_value_mechanisms", "cross_structure_contradictions"):
        v = obj.setdefault(key, [])
        if not isinstance(v, list):
            raise ValueError(f"L4 {key} must be a list")
        for item in v:
            if not isinstance(item, dict):
                raise ValueError(f"L4 {key} entries must be dicts with a non-empty paths list")
            paths = item.get("paths")
            if not isinstance(paths, list) or not paths or not all(isinstance(p, str) and p.strip() for p in paths):
                raise ValueError(f"L4 {key} entry must carry non-empty string paths")
    v = obj.setdefault("open_decisions", [])
    if not isinstance(v, list):
        raise ValueError("L4 open_decisions must be a list")
    for item in v:
        if not isinstance(item, str):
            raise ValueError("L4 open_decisions entries must be strings")


def write_distillation_outputs(
    run_dir: Path,
    canonical_records: list[dict[str, Any]],
    fold_receipts: list[dict[str, Any]],
    l3_map: dict[str, dict[str, Any]],
    l4_obj: dict[str, Any] | None,
    exclusions: list[dict[str, Any]],
    meta: dict[str, Any],
) -> None:
    dist_dir = run_dir / "distillation"
    dist_dir.mkdir(parents=True, exist_ok=True)

    # §5 Unified canonical stores: records.jsonl + fold_receipts.jsonl
    with (dist_dir / "records.jsonl").open("w", encoding="utf-8", newline="\n") as fh:
        for rec in canonical_records:
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")

    with (dist_dir / "fold_receipts.jsonl").open("w", encoding="utf-8", newline="\n") as fh:
        for fr in fold_receipts:
            fh.write(json.dumps(fr, ensure_ascii=False) + "\n")

    # Deterministic projections derived strictly from canonical_records + exclusions
    by_kind: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for rec in canonical_records:
        by_kind[rec["kind"]].append(rec)

    all_contradictions: list[Any] = list((l4_obj or {}).get("cross_structure_contradictions", []))
    for st, obj in sorted(l3_map.items()):
        for c in obj.get("contradictions", []):
            all_contradictions.append({"structure": st, "detail": c})
    for rec in canonical_records:
        if "CONTESTED" in rec.get("status", []):
            all_contradictions.append({"record_id": rec["id"], "structure": rec.get("structure", ""), "statement": rec["statement"], "sources": rec["sources"]})

    slop_exclusions = list(exclusions)
    for st, obj in sorted(l3_map.items()):
        for sx in obj.get("slop_exclusions", []):
            if isinstance(sx, dict):
                sx_copy = dict(sx)
                sx_copy.setdefault("reason", "l1_l2_slop_filter")
                sx_copy["structure"] = st
                slop_exclusions.append(sx_copy)

    deps = [
        {"id": r["id"], "structure": r.get("structure", ""), "assumptions": r["assumptions"], "dependencies": r["dependencies"]}
        for r in canonical_records
        if r.get("assumptions") or r.get("dependencies")
    ]
    open_decisions = list((l4_obj or {}).get("open_decisions", [])) + [
        {"id": r["id"], "structure": r.get("structure", ""), "statement": r["statement"], "sources": r["sources"]}
        for r in by_kind["open_question"]
    ]

    projections = {
        "core_invariants.json": {
            "meta": meta,
            "core_invariants": (l4_obj or {}).get("core_invariants", []),
            "mechanisms": (l4_obj or {}).get("high_value_mechanisms", []),
        },
        "definitions.json": by_kind["primitive"] + by_kind["definition"] + by_kind["law"] + by_kind["invariant"],
        "operations.json": by_kind["operation"] + by_kind["fence"] + by_kind["design_decision"],
        "dependencies.json": deps,
        "obstructions.json": by_kind["obstruction"],
        "negative_controls.json": by_kind["negative_control"],
        "contradictions.json": all_contradictions,
        "unresolved_decisions.json": open_decisions,
        "exclusions.json": slop_exclusions,
    }
    for fname, payload in projections.items():
        (dist_dir / fname).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    # Narrative CORE_INVARIANTS.md projection
    mod_counts = collections.Counter(r.get("modality", "design") for r in canonical_records)
    kind_counts = collections.Counter(r.get("kind", "invariant") for r in canonical_records)
    lines = [
        "# Core Invariants & Distilled Design Spine (`omega_engine_moscow`)",
        "",
        f"**Generated:** {meta['timestamp_utc']}  ",
        "**AuthorityEffect:** None.  ",
        f"**Git HEAD:** `{meta['git_head']}` | **Stop After:** `{meta['stop_after']}` | **Wave:** `{meta['wave']}` | **Batches:** `{meta['batch_count']}`",
        f"**Models:** `{', '.join(meta['models'])}`",
        "",
        f"**Canonical records (`records.jsonl`):** `{len(canonical_records)}` "
        f"(modalities: `{dict(mod_counts)}`, kinds: `{dict(kind_counts)}`)",
        "",
    ]
    if l4_obj:
        lines.extend(["## 1. Surviving Core Invariants (L4)", ""])
        for inv in l4_obj.get("core_invariants", []):
            structs = ", ".join(inv.get("structures", []))
            statuses = ", ".join(inv.get("status", ["RECOVERED"]))
            srcs = ", ".join(
                f"`{s.get('path', '')}:{s.get('lines', '')}`"
                for s in inv.get("sources", [])
                if isinstance(s, dict)
            )
            lines.append(
                f"- **{inv.get('id', 'CORE')}** [{inv.get('modality', 'design')} | {statuses}] ({structs}): "
                f"{inv.get('statement', '')}  \n  *Sources:* {srcs}"
            )
        lines.extend(["", "## 2. High-Value Mechanisms", ""])
        for m in l4_obj.get("high_value_mechanisms", []):
            paths = ", ".join(f"`{p}`" for p in m.get("paths", []))
            lines.append(f"- **{m.get('name', '')}** [{m.get('modality', 'implementation')}]: {m.get('summary', '')} ({paths})")

    lines.extend(["", "## 3. Preserved Negative Controls", ""])
    for nc in by_kind["negative_control"]:
        srcs = ", ".join(f"`{s.get('path', '')}`" for s in nc.get("sources", []) if isinstance(s, dict))
        lines.append(f"- **{nc['id']}** ({srcs}): {nc['statement']}")

    lines.extend(["", "## 4. Fold Accounting & Open Decisions", ""])
    incomplete_folds = [fr for fr in fold_receipts if not fr.get("complete")]
    lines.append(f"- Fold receipts: `{len(fold_receipts)}` total, `{len(incomplete_folds)}` incomplete.")
    for q in (l4_obj or {}).get("open_decisions", []):
        lines.append(f"- **Open Decision:** {q}")

    (dist_dir / "CORE_INVARIANTS.md").write_text("\n".join(lines) + "\n", encoding="utf-8")


def write_wave0_calibration_report(
    repo_root: Path,
    run_dir: Path,
    canonical_records: list[dict[str, Any]],
    fold_receipts: list[dict[str, Any]],
    manifest_rows: list[dict[str, Any]],
    l4_obj: dict[str, Any] | None,
) -> None:
    """R09: evaluation instrument only. Runs after the automated output is frozen by hash."""
    dist = run_dir / "distillation"
    freeze = {
        name: sha256_bytes((dist / name).read_bytes())
        for name in ("records.jsonl", "core_invariants.json", "fold_receipts.jsonl")
        if (dist / name).is_file()
    }
    (dist / "freeze.json").write_text(json.dumps(freeze, indent=2) + "\n", encoding="utf-8")
    manual_path = repo_root / "experiments" / "anomalon" / "omega_engine_moscow" / "woland" / "002_first_consolidation.md"
    manual_text = manual_path.read_text(encoding="utf-8", errors="replace").lower() if manual_path.is_file() else ""
    rec_blob = json.dumps(canonical_records).lower() + "\n" + json.dumps(l4_obj or {}).lower()
    rows = []
    for label, tok in CALIBRATION_CONCEPTS:
        rows.append((label, tok in manual_text, tok in rec_blob))
    toks = [t for _, t in CALIBRATION_CONCEPTS]
    unmatched = [r for r in canonical_records if not any(t in json.dumps(r).lower() for t in toks)]
    mod_counts = collections.Counter(r.get("modality", "design") for r in canonical_records)
    kind_counts = collections.Counter(r.get("kind", "invariant") for r in canonical_records)
    unaccounted = sum(len(fr.get("unaccounted_ids", [])) for fr in fold_receipts)
    lines = [
        "# Wave 0 Calibration Comparison (`omega_engine/moscow/*` vs manual `002_first_consolidation.md`)",
        "",
        "**AuthorityEffect:** None. Evaluation instrument only; not an answer key.",
        f"**Frozen output hashes:** `{json.dumps(freeze)}`",
        f"**Wave 0 inputs (held strictly separate from 002/003):** `{len(manifest_rows)}` files",
        f"**Recovered atomic records:** `{len(canonical_records)}`",
        f"**Modalities:** `{dict(mod_counts)}` | **Kinds:** `{dict(kind_counts)}`",
        f"**Fold receipts:** `{len(fold_receipts)}`; unaccounted-then-carried-forward IDs: `{unaccounted}`",
        f"**Records matching no manual concept (candidate new discoveries, not errors):** `{len(unmatched)}`",
        "",
        "## Keyword Recall (not semantic fidelity) vs Manual Consolidation",
        "",
        "| Concept | In Manual `002` | In Automated Wave 0 |",
        "| --- | :---: | :---: |",
    ]
    for label, m_hit, a_hit in rows:
        lines.append(f"| {label} | {'yes' if m_hit else 'no'} | {'yes' if a_hit else 'no'} |")
    (dist / "wave0_calibration.md").write_text("\n".join(lines) + "\n", encoding="utf-8")


def resolve_structures_arg(args: argparse.Namespace) -> set[str]:
    if args.wave == "0":
        return set()
    if args.wave in WAVE_PRESETS:
        return set(WAVE_PRESETS[args.wave])
    if args.wave == "all":
        return set()
    return set(s.strip() for s in args.structures.split(",") if s.strip())


def cmd_smoke(args: argparse.Namespace, api_key: str) -> None:
    models = list(args.models)
    if args.use_final_paid:
        for fm in args.final_models:
            if fm not in models:
                models.append(fm)
    print(f"Testing {len(models)} OpenRouter models...")
    for m in models:
        t0 = time.time()
        try:
            _, content = call_openrouter(
                api_key=api_key,
                model=m,
                system_prompt='Return ONLY valid JSON: {"ok": true, "model": "..."}.',
                user_prompt=f"Ping for model {m}. Reply with JSON only.",
                temperature=0.0,
                max_tokens=1024,
                timeout_s=45.0,
            )
            obj = extract_json_object(content)
            print(f"  PASS  {m:40s} ({time.time() - t0:.2f}s) -> {json.dumps(obj)}")
        except Exception as exc:
            print(f"  FAIL  {m:40s} ({time.time() - t0:.2f}s) -> {exc}")


def cmd_plan(args: argparse.Namespace, repo_root: Path, moscow_root: Path) -> None:
    run_dir = Path(args.out_dir) if args.out_dir else (
        moscow_root / "analyze_routine" / "runs" / dt.datetime.now().strftime("%Y%m%d_%H%M%S")
    )
    structures = resolve_structures_arg(args)
    relations = set(r.strip() for r in args.relations.split(",") if r.strip())
    extensions = {e if e.startswith(".") else f".{e}" for e in args.extensions.split(",") if e.strip()}
    extra_roots = [e.strip() for e in str(getattr(args, "extra_roots", "") or "").split(",") if e.strip()]
    if args.wave == "0" and extra_roots:
        raise ValueError(f"M-01: --extra-roots is forbidden on sealed Wave 0: {extra_roots}")
    candidates, manifest_rows, exclusions, git_head = collect_corpus_candidates(
        repo_root=repo_root,
        moscow_root=moscow_root,
        run_dir=run_dir,
        wave=args.wave,
        structures=structures,
        relations=relations,
        extensions=extensions,
        extra_roots=extra_roots,
        max_file_bytes=args.max_file_bytes,
        snapshot_dirty=not args.no_snapshot_dirty,
    )
    if args.wave == "0":
        expected_paths = set(WAVE0_PATHS)
        actual_paths = {str(m.get("path", "")) for m in manifest_rows}
        if actual_paths != expected_paths:
            missing = sorted(expected_paths - actual_paths)
            unexpected = sorted(actual_paths - expected_paths)
            raise RuntimeError(f"R09 sealed Wave 0 manifest mismatch: missing={missing} unexpected={unexpected}")
    batches = pack_batches(candidates, args.max_batch_tokens)
    write_l0_artifacts(run_dir, batches, manifest_rows, exclusions)

    by_struct: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for b in batches:
        by_struct[b["structure"]].append(b)
    excl_counts = collections.Counter(e["reason"] for e in exclusions)
    print(f"Plan written to {run_dir} (wave={args.wave}, git_head={git_head[:10]})")
    print(
        f"Total batches: {len(batches)}, unique files: {len(manifest_rows)}, "
        f"est_tokens: {sum(b['est_tokens'] for b in batches):,}, exclusions: {dict(excl_counts)}"
    )
    for st, blist in sorted(by_struct.items()):
        print(
            f"  {st:28s}: batches={len(blist):3d}, files={sum(b['file_count'] for b in blist):4d}, "
            f"est_tokens={sum(b['est_tokens'] for b in blist):9,d}"
        )


ALLOWED_PAID_MODELS: set[str] = set()


def authorize_model(model, allowed_free=True, allow_paid_models=None) -> bool:
    if model is None:
        raise PermissionError("R12: model is required")
    model_str = str(model)
    if allow_paid_models is None:
        allow_paid_models = globals().get("ALLOWED_PAID_MODELS", set())
    if isinstance(allow_paid_models, bool):
        allow_paid_models = set(globals().get("ALLOWED_PAID_MODELS", set())) if allow_paid_models else set()
    try:
        if model_str in allow_paid_models:
            return True
    except TypeError:
        pass
    if isinstance(allowed_free, (list, tuple, set, frozenset)):
        if model_str in allowed_free:
            return True
        if model_str.endswith(":free"):
            return True
    elif allowed_free:
        if model_str.endswith(":free"):
            return True
    raise PermissionError(f"R12: model {model_str!r} is not authorized (paid models require --use-final-paid and an explicit allowlist)")


def load_lineage_map(path: str) -> dict[str, str]:
    if not path:
        return {}
    p = Path(path)
    try:
        text = p.read_text(encoding="utf-8")
    except OSError:
        return {}
    text = text.strip()
    if not text:
        return {}
    try:
        data = json.loads(text)
    except Exception:
        out: dict[str, str] = {}
        for line in text.splitlines():
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            if "=" in line and len(line.split()) == 1:
                k, v = line.split("=", 1)
                out[k.strip()] = v.strip()
            else:
                parts = line.split()
                if len(parts) >= 2:
                    out[parts[0]] = parts[1]
        return out
    if isinstance(data, dict):
        return {str(k): str(v) for k, v in data.items()}
    if isinstance(data, list):
        out2: dict[str, str] = {}
        for item in data:
            if isinstance(item, dict) and "path" in item:
                out2[str(item["path"])] = str(item.get("lineage_id", ""))
        return out2
    return {}


def verify_manifest_custody(repo_root, run_dir, rows, require_snapshot=True) -> list[str]:
    defects: list[str] = []
    for row in rows or []:
        path = str(row.get("path", ""))
        expected = str(row.get("sha256", ""))
        ok = False
        candidates: list[Path] = []
        if path:
            candidates.append(Path(repo_root) / path)
        snap_rel = str(row.get("snapshot_rel") or "")
        if snap_rel:
            candidates.append(Path(run_dir) / snap_rel)
        for cand in candidates:
            try:
                data = cand.read_bytes()
            except OSError:
                continue
            if sha256_bytes(data) == expected:
                ok = True
                break
        if not ok:
            defects.append(f"custody_sha_mismatch:{path}")
        if require_snapshot and row.get("dirty_in_worktree") and not snap_rel:
            defects.append(f"dirty_without_snapshot:{path}")
    return defects


def dedupe_ids(records, seen=None):
    if seen is None:
        seen = set()
    for rec in records or []:
        if not isinstance(rec, dict):
            continue
        rid = str(rec.get("id") or "")
        if not rid:
            continue
        if rid in seen:
            n = 2
            while f"{rid}#{n}" in seen:
                n += 1
            new_id = f"{rid}#{n}"
            rec["id"] = new_id
            seen.add(new_id)
        else:
            seen.add(rid)
    return records


def runner_digest() -> str:
    try:
        return sha256_bytes(Path(__file__).read_bytes().replace(b"\r\n", b"\n"))
    except OSError:
        return ""


def cache_binding(stage, inputs, git_head, models) -> str:
    payload = {
        "stage": stage,
        "inputs": inputs,
        "git_head": git_head,
        "runner_version": RUNNER_VERSION,
        "runner_sha256": runner_digest(),
        "prompt_version": RUNNER_VERSION,
        "schema_version": RUNNER_VERSION,
        "models": list(models) if isinstance(models, (list, tuple, set, frozenset)) else models,
    }
    return sha256_bytes(json.dumps(payload, sort_keys=True, default=str).encode("utf-8"))


def call_openrouter_checked(*args, **kwargs):
    _model = kwargs.get("model")
    if _model is None and len(args) >= 2:
        _model = args[1]
    if _model is not None:
        authorize_model(_model, True, globals().get("ALLOWED_PAID_MODELS", set()))
    return call_openrouter(*args, **kwargs)


try:
    _orig_call_openrouter = call_openrouter
except NameError:
    _orig_call_openrouter = None

if _orig_call_openrouter is not None:
    def call_openrouter(*args, **kwargs):  # type: ignore[no-redef]
        _model = kwargs.get("model")
        if _model is None and len(args) >= 2:
            _model = args[1]
        if _model is not None:
            authorize_model(_model, True, globals().get("ALLOWED_PAID_MODELS", set()))
        return _orig_call_openrouter(*args, **kwargs)


def cmd_run(args: argparse.Namespace, repo_root: Path, moscow_root: Path, api_key: str) -> None:
    global CONTEXT_TOKEN_LIMIT, ALLOWED_PAID_MODELS
    CONTEXT_TOKEN_LIMIT = int(getattr(args, "max_context_tokens", 64000) or 64000)
    raw_max_out = getattr(args, "max_output_tokens", 8192)
    max_output_tokens = 8192 if raw_max_out is None else int(raw_max_out)
    raw_max_fold = getattr(args, "max_fold_tokens", 24000)
    max_fold_tokens = 24000 if raw_max_fold is None else int(raw_max_fold)
    if max_output_tokens <= 0 or max_output_tokens >= CONTEXT_TOKEN_LIMIT:
        raise ValueError(f"R07: max_output_tokens ({max_output_tokens}) must be in (0, max_context_tokens={CONTEXT_TOKEN_LIMIT})")
    if max_fold_tokens <= 0:
        raise ValueError(f"R07: max_fold_tokens ({max_fold_tokens}) must be positive")
    if getattr(args, "use_final_paid", False):
        ALLOWED_PAID_MODELS = set(getattr(args, "final_models", []) or [])
    else:
        ALLOWED_PAID_MODELS = set()
    run_dir = Path(args.out_dir) if getattr(args, "out_dir", "") else (
        moscow_root / "analyze_routine" / "runs" / dt.datetime.now().strftime("%Y%m%d_%H%M%S")
    )
    if (run_dir / "INCOMPLETE.json").is_file():
        raise RuntimeError(f"R01: refusing to run in {run_dir}: INCOMPLETE.json present; partial outputs ineligible for reuse")
    structures = resolve_structures_arg(args)
    relations = set(r.strip() for r in str(getattr(args, "relations", "defines") or "").split(",") if r.strip())
    extensions = {e if e.startswith(".") else f".{e}" for e in str(getattr(args, "extensions", ".md") or ".md").split(",") if e.strip()}
    extra_roots = [e.strip() for e in str(getattr(args, "extra_roots", "") or "").split(",") if e.strip()]
    if getattr(args, "wave", None) == "0" and extra_roots:
        raise ValueError(f"M-01: --extra-roots is forbidden on sealed Wave 0: {extra_roots}")
    candidates, manifest_rows, exclusions, git_head = collect_corpus_candidates(
        repo_root=repo_root,
        moscow_root=moscow_root,
        run_dir=run_dir,
        wave=args.wave,
        structures=structures,
        relations=relations,
        extensions=extensions,
        extra_roots=extra_roots,
        max_file_bytes=int(getattr(args, "max_file_bytes", 65536) or 65536),
        snapshot_dirty=not getattr(args, "no_snapshot_dirty", False),
        lineage_map=load_lineage_map(str(getattr(args, "lineage_map", "") or "")),
    )
    if getattr(args, "wave", None) == "0":
        expected_paths = set(WAVE0_PATHS)
        actual_paths = {str(m.get("path", "")) for m in manifest_rows}
        if actual_paths != expected_paths:
            missing = sorted(expected_paths - actual_paths)
            unexpected = sorted(actual_paths - expected_paths)
            raise RuntimeError(f"R09 sealed Wave 0 manifest mismatch: missing={missing} unexpected={unexpected}")
    manifest_by_path = {m["path"]: m for m in manifest_rows}
    custody_defects = verify_manifest_custody(repo_root, run_dir, manifest_rows, require_snapshot=not getattr(args, "no_snapshot_dirty", False))
    if custody_defects:
        raise RuntimeError("R01 manifest custody defects: " + "; ".join(custody_defects[:20]) + (f" (+{len(custody_defects) - 20} more)" if len(custody_defects) > 20 else ""))
    loader = PinnedLoader(repo_root, run_dir, manifest_by_path)
    ctx = {"manifest": manifest_by_path, "loader": loader}
    all_batches = pack_batches(candidates, int(getattr(args, "max_batch_tokens", 24000) or 24000))
    batches = list(all_batches)
    is_partial = False
    if int(getattr(args, "max_batches", 0) or 0) > 0 and len(batches) > int(getattr(args, "max_batches", 0)):
        batches = batches[: int(getattr(args, "max_batches", 0))]
        is_partial = True
    write_l0_artifacts(run_dir, batches, manifest_rows, exclusions)
    scheduled_files = len({it["path"] for b in batches for it in b["items"]})
    scheduled_segments = sum(len(b["items"]) for b in batches)
    meta = {
        "runner_version": RUNNER_VERSION,
        "runner_sha256": runner_digest(),
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "run_id": run_dir.name,
        "git_head": git_head,
        "wave": args.wave,
        "stop_after": args.stop_after,
        "run_completeness": "PARTIAL" if is_partial else "FULL",
        "manifest_files": len(manifest_rows),
        "manifest_segments": len(candidates),
        "scheduled_files": scheduled_files,
        "scheduled_segments": scheduled_segments,
        "batch_count": len(batches),
        "models": list(getattr(args, "models", []) or []),
        "max_context_tokens": CONTEXT_TOKEN_LIMIT,
        "max_output_tokens": max_output_tokens,
        "max_fold_tokens": max_fold_tokens,
    }
    if args.stop_after == "l0":
        write_distillation_outputs(run_dir, [], [], {}, None, exclusions, meta)
        print(f"Stopped after L0 -> {run_dir}")
        return
    l1_dir, l2_dir, l3_dir = run_dir / "l1", run_dir / "l2", run_dir / "l3"
    for d in (l1_dir, l2_dir, l3_dir):
        d.mkdir(parents=True, exist_ok=True)
    models = list(args.models)
    print(f"Running L1 across {len(batches)} batches (wave={args.wave}, stop_after={args.stop_after}, workers={args.workers}) -> {run_dir}")

    def run_l1(idx_b: tuple[int, dict[str, Any]]) -> tuple[str, dict[str, Any]]:
        idx, batch = idx_b
        bid = batch["batch_id"]
        out_json = l1_dir / f"{bid}.json"
        expected_binding = cache_binding("L1", {"batch_id": bid, "input_sha256": batch.get("input_sha256"), "structure": batch.get("structure")}, git_head, models)
        if out_json.is_file():
            try:
                cached = json.loads(out_json.read_text(encoding="utf-8"))
            except Exception:
                cached = None
            if cached and cached.get("input_sha256") == batch["input_sha256"] and cached.get("status") == "OK" and cached.get("binding") == expected_binding and isinstance(cached.get("parsed"), dict):
                parsed = cached["parsed"]
                enforce_m03_and_normalize_records(parsed, manifest_by_path, None, loader)
                apply_citation_gate(parsed.get("records", []), manifest_by_path)
                return bid, parsed
        used_model, parsed, raw_resp, content = call_with_failover(
            api_key=api_key,
            models=models,
            start_idx=idx,
            system_prompt=L1_SYSTEM,
            user_prompt=l1_user_prompt(batch),
            validator=validate_l1,
            temperature=0.0,
            max_tokens=max_output_tokens,
        )
        enforce_m03_and_normalize_records(parsed, manifest_by_path, None, loader)
        apply_citation_gate(parsed.get("records", []), manifest_by_path)
        (l1_dir / f"{bid}.raw.txt").write_text(content, encoding="utf-8")
        record = {
            "batch_id": bid,
            "structure": batch["structure"],
            "input_sha256": batch["input_sha256"],
            "model": used_model,
            "usage": raw_resp.get("usage") if isinstance(raw_resp, dict) else None,
            "status": "OK",
            "binding": expected_binding,
            "parsed": parsed,
        }
        out_json.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
        print(f"  L1 {bid} ({batch['structure']}, {batch['file_count']} files, records={len(parsed['records'])}) -> {used_model}")
        return bid, parsed

    l1_by_struct: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
        futs = [pool.submit(run_l1, (i, b)) for i, b in enumerate(batches)]
        for fut, b in zip(futs, batches):
            _, parsed = fut.result()
            l1_by_struct[b["structure"]].append(parsed)
    for st_key, plist in l1_by_struct.items():
        seen_ids: set[str] = set()
        for p_obj in plist:
            dedupe_ids(p_obj.get("records", []), seen_ids)
    total_l1_recs = sum(len(p.get("records", [])) for plist in l1_by_struct.values() for p in plist)
    if args.wave == "0" and total_l1_recs == 0:
        raise RuntimeError("M-01: empty L1 extraction on non-empty Wave 0 calibration corpus")
    if args.stop_after == "l1":
        l1_records = [
            {**r, "structure": st}
            for st, plist in sorted(l1_by_struct.items())
            for p in plist
            for r in p.get("records", [])
        ]
        write_distillation_outputs(run_dir, l1_records, [], {}, None, exclusions, meta)
        if args.wave == "0":
            write_wave0_calibration_report(repo_root, run_dir, l1_records, [], manifest_rows, None)
        print(f"Stopped after L1 -> {run_dir / 'distillation'}")
        return
    l2_default = "nvidia/nemotron-3-ultra-550b-a55b:free" if "nvidia/nemotron-3-ultra-550b-a55b:free" in models else models[0]
    l2_model = args.l2_model or l2_default
    final_pool = list(args.final_models) if args.use_final_paid else list(models)
    fold_receipts: list[dict[str, Any]] = []
    l2_map: dict[str, dict[str, Any]] = {}
    l2_models_used: dict[str, set[str]] = collections.defaultdict(set)
    max_fold_calls = int(getattr(args, "max_fold_calls", 40) or 40)
    fold_call_counts: dict[str, int] = {}

    def recursive_fold_l2(structure: str, chunks: list[dict[str, Any]], l2_pool: list[str], depth_tag: str = "root", depth: int = 0, _is_merge: bool = False) -> tuple[str, dict[str, Any], dict[str, Any]]:
        if depth > 8:
            raise BudgetObstruction(f"R07: L2 recursion depth cap exceeded for {structure} at {depth_tag}")
        incoming_recs = [r for ch in chunks for r in ch.get("records", [])]
        dedupe_ids(incoming_recs, set())
        incoming_ids = [r["id"] for r in incoming_recs if r.get("id")]
        if len(incoming_ids) != len(set(incoming_ids)):
            raise FoldRejected(f"R05 duplicate incoming ids in L2 {structure}: {incoming_ids[:5]}")
        def _fold_fits(prompt_text: str) -> bool:
            return prompt_fits(L2_SYSTEM, prompt_text, max_output_tokens) and estimate_tokens(prompt_text) <= max_fold_tokens

        user = l2_user_prompt(structure, chunks, incoming_ids)
        if _fold_fits(user):
            fold_call_counts[structure] = fold_call_counts.get(structure, 0) + 1
            if fold_call_counts[structure] > max_fold_calls:
                raise BudgetObstruction(f"R07: no progress; max_fold_calls exceeded for {structure} ({fold_call_counts[structure]} > {max_fold_calls})")
            used_m, obj, raw_r, _content = call_with_failover(
                api_key=api_key,
                models=l2_pool,
                start_idx=0,
                system_prompt=L2_SYSTEM,
                user_prompt=user,
                validator=make_fold_validator(incoming_recs, ctx, validate_l2),
                temperature=0.0,
                max_tokens=max_output_tokens,
            )
            l2_models_used[structure].add(used_m)
            obj.setdefault("fold_excluded", [])
            obj.setdefault("contradictions", [])
            obj.setdefault("slop_exclusions", [])
            provider_count = len(obj.get("records", [])) + len(obj.get("fold_excluded", []))
            rc = finalize_fold_receipt('L2', structure, depth_tag, incoming_recs, obj)
            fold_receipts.append(rc)
            if _is_merge and incoming_recs and provider_count >= len(incoming_recs):
                raise BudgetObstruction(f"R07: no progress in L2 merge for {structure} at {depth_tag}: provider returned {provider_count} >= incoming {len(incoming_recs)}")
            return used_m, obj, raw_r
        if depth >= 8:
            raise BudgetObstruction(f"R07: L2 depth cap 8 exceeded for {structure} at {depth_tag}")
        if len(chunks) > 1:
            mid = max(1, len(chunks) // 2)
            part1, part2 = chunks[:mid], chunks[mid:]
        else:
            recs_one = chunks[0].get("records", []) if chunks else []
            if len(recs_one) <= 1:
                bad_id = recs_one[0].get("id", "?") if recs_one else "?"
                raise BudgetObstruction(f"R07: cannot split single-record chunk for {structure}: record {bad_id} exceeds budget alone")
            midr = max(1, len(recs_one) // 2)
            c0 = dict(chunks[0])
            c0["records"] = recs_one[:midr]
            c1 = dict(chunks[0])
            c1["records"] = recs_one[midr:]
            c1["contradictions"] = []
            c1["slop_exclusions"] = []
            if "fold_excluded" in c1:
                c1["fold_excluded"] = []
            part1, part2 = [c0], [c1]
        sub_results: list[dict[str, Any]] = []
        used_m = l2_pool[0] if l2_pool else ""
        raw_r: dict[str, Any] = {}
        for idx_part, part in enumerate((part1, part2)):
            used_m, sub_obj, raw_r = recursive_fold_l2(structure, part, l2_pool, f"{depth_tag}.{idx_part}", depth + 1, False)
            sub_results.append(sub_obj)
        merged_ids = [r["id"] for sr in sub_results for r in sr.get("records", []) if r.get("id")]
        merged_user = l2_user_prompt(structure, sub_results, merged_ids)
        if _fold_fits(merged_user):
            return recursive_fold_l2(structure, sub_results, l2_pool, depth_tag, depth + 1, True)
        merged_obj: dict[str, Any] = {
            "records": [r for sr in sub_results for r in sr.get("records", [])],
            "fold_excluded": [x for sr in sub_results for x in sr.get("fold_excluded", [])],
            "contradictions": [x for sr in sub_results for x in sr.get("contradictions", [])],
            "slop_exclusions": [x for sr in sub_results for x in sr.get("slop_exclusions", [])],
        }
        fold_receipts.append({'layer': 'L2', 'structure': structure, 'fold_id': depth_tag + '.deferred', 'complete': True, 'note': 'R07: merge deferred; sub-folds concatenated'})
        return used_m, merged_obj, raw_r

    for st, l1_list in sorted(l1_by_struct.items()):
        l2_pool = [l2_model, *[m for m in models if m != l2_model]]
        l2_pool = list(dict.fromkeys(l2_pool))
        incoming_cache_recs = [r for p in l1_list for r in p.get("records", [])]
        dedupe_ids(incoming_cache_recs, set())
        cache_inputs_l2 = [
            {"id": r.get("id"), "statement": r.get("statement"), "modality": r.get("modality"), "status": r.get("status"), "sources": r.get("sources")}
            for r in incoming_cache_recs
        ]
        expected_binding_l2 = cache_binding("L2", cache_inputs_l2, git_head, l2_pool)
        l2_path = l2_dir / f"{st}.json"
        l2_obj = None
        used_l2 = l2_model
        if l2_path.is_file():
            try:
                cached2 = json.loads(l2_path.read_text(encoding="utf-8"))
            except Exception:
                cached2 = None
            if cached2 and cached2.get("binding") == expected_binding_l2 and isinstance(cached2.get("parsed"), dict):
                candidate = cached2["parsed"]
                try:
                    enforce_m03_and_normalize_records(candidate, manifest_by_path, None, loader)
                    apply_citation_gate(candidate.get("records", []), manifest_by_path)
                    conserve_fold(incoming_cache_recs, candidate)
                except FoldRejected:
                    candidate = None
                if candidate is not None:
                    l2_obj = candidate
                    used_l2 = cached2.get("model", l2_model)
                    for cm in (cached2.get("models_used") or [used_l2]):
                        l2_models_used[st].add(cm)
                    for rcached in cached2.get("fold_receipts", []) or []:
                        fold_receipts.append(rcached)
        if l2_obj is None:
            receipts_before = len(fold_receipts)
            used_l2, l2_obj, raw2 = recursive_fold_l2(st, l1_list, l2_pool)
            l2_models_used[st].add(used_l2)
            dedupe_ids(l2_obj.get("records", []), set())
            struct_receipts = fold_receipts[receipts_before:]
            try:
                l2_path.write_text(json.dumps({"structure": st, "model": used_l2, "models_used": sorted(l2_models_used[st]), "usage": raw2.get("usage") if isinstance(raw2, dict) else None, "binding": expected_binding_l2, "fold_receipts": struct_receipts, "parsed": l2_obj}, indent=2) + "\n", encoding="utf-8")
            except Exception:
                pass
        l2_map[st] = l2_obj
        print(f"  L2 {st} -> {sorted(l2_models_used[st])} (records={len(l2_obj.get('records', []))})")
    if args.stop_after == "l2":
        l2_records = [
            {**r, "structure": st}
            for st, obj in sorted(l2_map.items())
            for r in obj.get("records", [])
        ]
        write_distillation_outputs(run_dir, l2_records, fold_receipts, {}, None, exclusions, meta)
        if args.wave == "0":
            write_wave0_calibration_report(repo_root, run_dir, l2_records, fold_receipts, manifest_rows, None)
        print(f"Stopped after L2 -> {run_dir / 'distillation'}")
        return

    def audit_structure(st: str, l2_obj: dict[str, Any], l3_order: list[str]) -> tuple[str, dict[str, Any], list[str]]:
        recs_all = list(l2_obj.get("records", []))
        ids_all = [r.get("id") for r in recs_all]
        if len(ids_all) != len(set(ids_all)):
            raise FoldRejected(f"R05 duplicate ids in L3 input {st}: {[i for i in ids_all if ids_all.count(i) > 1][:5]}")
        empty_dossier = {"structure": st, "records": [], "fold_excluded": [], "contradictions": [], "slop_exclusions": []}
        base_prompt = l3_user_prompt(st, empty_dossier, [], [])
        budget_total = CONTEXT_TOKEN_LIMIT - max_output_tokens - estimate_tokens(L3_SYSTEM) - estimate_tokens(base_prompt)
        group_budget = min(budget_total // 2, max_fold_tokens)
        if group_budget <= 0:
            raise BudgetObstruction(f"R07: L3 budget non-positive for {st}: {group_budget}")
        groups: list[list[dict[str, Any]]] = []
        cur: list[dict[str, Any]] = []
        cur_tokens = 0
        for r in recs_all:
            t = estimate_tokens(json.dumps(r, indent=1))
            if t > group_budget:
                raise BudgetObstruction(f"R07: single L3 record too large {r.get('id')} tokens={t} budget={group_budget}")
            if cur and cur_tokens + t > group_budget:
                groups.append(cur)
                cur = [r]
                cur_tokens = t
            else:
                cur.append(r)
                cur_tokens += t
        if cur or not groups:
            groups.append(cur)
        merged: dict[str, Any] = {
            "records": [],
            "fold_excluded": [],
            "contradictions": copy.deepcopy(l2_obj.get("contradictions", [])),
            "slop_exclusions": copy.deepcopy(l2_obj.get("slop_exclusions", [])),
            "audit_flags": [],
        }
        all_bad_refs: list[str] = []
        used_model = l3_order[0] if l3_order else ""
        for gi, grp in enumerate(groups):
            sub = {
                "structure": st,
                "records": [{k: v for k, v in r.items() if k != "parent_ids"} for r in grp],
                "fold_excluded": [],
                "contradictions": [],
                "slop_exclusions": [],
            }
            bad_refs, excerpts = gather_l0_descent_excerpts(repo_root, grp, manifest_by_path, loader=loader)
            all_bad_refs.extend(bad_refs)
            fixed = estimate_tokens(L3_SYSTEM) + estimate_tokens(l3_user_prompt(st, sub, bad_refs, [])) + max_output_tokens
            group_ex, left = select_excerpt_group(excerpts, CONTEXT_TOKEN_LIMIT - fixed)
            while group_ex and not prompt_fits(L3_SYSTEM, l3_user_prompt(st, sub, bad_refs, group_ex), max_output_tokens):
                group_ex.pop()
                left += 1
            base_validator = make_fold_validator(grp, ctx, validate_l3)

            def _make_validator(bv=base_validator):
                def _v(obj):
                    bv(obj)
                    if "audit_flags" in obj and not isinstance(obj.get("audit_flags"), list):
                        raise ValueError("L3 audit_flags must be a list")
                    obj.setdefault("audit_flags", [])
                return _v

            used_model, obj, _raw3, _content3 = call_with_failover(
                api_key=api_key,
                models=l3_order,
                start_idx=0,
                system_prompt=L3_SYSTEM,
                user_prompt=l3_user_prompt(st, sub, bad_refs, group_ex),
                validator=_make_validator(),
                temperature=0.0,
                max_tokens=max_output_tokens,
            )
            obj.setdefault("fold_excluded", [])
            obj.setdefault("contradictions", [])
            obj.setdefault("slop_exclusions", [])
            obj.setdefault("audit_flags", [])
            rc = finalize_fold_receipt('L3', st, 'audit.' + st + '.' + str(gi), grp, obj)
            fold_receipts.append(rc)
            merged["records"].extend(obj.get("records", []))
            merged["fold_excluded"].extend(obj.get("fold_excluded", []))
            merged["contradictions"].extend(obj.get("contradictions", []))
            merged["slop_exclusions"].extend(obj.get("slop_exclusions", []))
            if isinstance(obj.get("audit_flags", []), list):
                merged["audit_flags"].extend(obj.get("audit_flags", []))
            if left > 0:
                merged["audit_flags"].append(f"R04: semantic support not assessed for {left} excerpt(s) (budget)")
        return used_model, merged, all_bad_refs

    l3_map: dict[str, dict[str, Any]] = {}
    for st, l2_obj in sorted(l2_map.items()):
        used_l2_set = sorted(l2_models_used[st])
        used_l2_fams = {model_family(m) for m in used_l2_set}
        if args.l3_model:
            if model_family(args.l3_model) in used_l2_fams:
                raise RuntimeError(f"M-08 cross-family violation: --l3-model={args.l3_model!r} overlaps L2 model families {sorted(used_l2_fams)}.")
            l3_primary = args.l3_model
        else:
            eligible_final = [m for m in final_pool if model_family(m) not in used_l2_fams]
            if not eligible_final:
                raise RuntimeError(f"M-08 cross-family violation: no model in {final_pool} avoids L2 families {sorted(used_l2_fams)}")
            l3_primary = eligible_final[0]
        l3_order = [l3_primary] + [m for m in final_pool if m != l3_primary and model_family(m) not in used_l2_fams] + [m for m in models if model_family(m) not in used_l2_fams]
        l3_order = list(dict.fromkeys(l3_order))
        incoming_l2_recs = list(l2_obj.get("records", []))
        ids_in = [r.get("id") for r in incoming_l2_recs]
        if len(ids_in) != len(set(ids_in)):
            raise FoldRejected(f"R05 duplicate ids in L3 input {st}")
        cache_inputs_l3 = [
            {"id": r.get("id"), "statement": r.get("statement"), "modality": r.get("modality"), "status": r.get("status"), "sources": r.get("sources")}
            for r in incoming_l2_recs
        ]
        expected_binding_l3 = cache_binding("L3", cache_inputs_l3, git_head, l3_order)
        l3_path = l3_dir / f"{st}.json"
        l3_obj = None
        used_l3 = l3_primary
        bad_refs: list[str] = []
        if l3_path.is_file():
            try:
                cached3 = json.loads(l3_path.read_text(encoding="utf-8"))
            except Exception:
                cached3 = None
            if cached3 and cached3.get("binding") == expected_binding_l3 and isinstance(cached3.get("parsed"), dict):
                candidate3 = cached3["parsed"]
                try:
                    enforce_m03_and_normalize_records(candidate3, manifest_by_path, None, loader)
                    apply_citation_gate(candidate3.get("records", []), manifest_by_path)
                    conserve_fold(incoming_l2_recs, candidate3)
                except FoldRejected:
                    candidate3 = None
                if candidate3 is not None:
                    l3_obj = candidate3
                    used_l3 = cached3.get("model", l3_primary)
                    bad_refs = list(cached3.get("bad_refs", []) or [])
                    if not bad_refs:
                        bad_refs, _ex = gather_l0_descent_excerpts(repo_root, incoming_l2_recs, manifest_by_path, loader=loader)
                    for rcached in cached3.get("fold_receipts", []) or []:
                        fold_receipts.append(rcached)
        if l3_obj is None:
            receipts_before = len(fold_receipts)
            used_l3, l3_obj, bad_refs = audit_structure(st, l2_obj, l3_order)
            dedupe_ids(l3_obj.get("records", []), set())
            struct_receipts = fold_receipts[receipts_before:]
            try:
                l3_path.write_text(json.dumps({"structure": st, "model": used_l3, "usage": None, "bad_refs": bad_refs, "binding": expected_binding_l3, "fold_receipts": struct_receipts, "parsed": l3_obj}, indent=2) + "\n", encoding="utf-8")
            except Exception:
                pass
        l3_map[st] = l3_obj
        print(f"  L3 {st} audited by {used_l3} (bad_refs={len(bad_refs)}, flags={len(l3_obj.get('audit_flags', []))})")
    canonical_records = [
        {**r, "structure": st}
        for st, obj in sorted(l3_map.items())
        for r in obj.get("records", [])
    ]
    if args.stop_after == "l3":
        write_distillation_outputs(run_dir, canonical_records, fold_receipts, l3_map, None, exclusions, meta)
        if args.wave == "0":
            write_wave0_calibration_report(repo_root, run_dir, canonical_records, fold_receipts, manifest_rows, None)
        print(f"Stopped after L3 -> {run_dir / 'distillation'}")
        return
    all_bad, _all_ex = gather_l0_descent_excerpts(repo_root, canonical_records, manifest_by_path, loader=loader)
    base_l4_prompt = l4_user_prompt({}, [])
    l4_budget_total = CONTEXT_TOKEN_LIMIT - max_output_tokens - estimate_tokens(L4_SYSTEM) - estimate_tokens(base_l4_prompt)
    group_budget_l4 = (l4_budget_total * 3) // 4
    if group_budget_l4 <= 0:
        raise BudgetObstruction(f"R07: L4 budget non-positive: {group_budget_l4}")
    groups_l4: list[tuple[str, dict[str, dict[str, Any]]]] = []
    cur_map: dict[str, dict[str, Any]] = {}
    cur_tokens_l4 = 0
    for st in sorted(l3_map.keys()):
        st_obj = l3_map[st]
        recs_st = st_obj.get("records", [])
        ids_st = [r.get("id") for r in recs_st]
        if len(ids_st) != len(set(ids_st)):
            raise FoldRejected(f"R05 duplicate ids in L4 input {st}")
        t_st = estimate_tokens(json.dumps({st: st_obj}, indent=1))
        if t_st <= group_budget_l4:
            if cur_map and cur_tokens_l4 + t_st > group_budget_l4:
                groups_l4.append(("+".join(cur_map.keys()), cur_map))
                cur_map = {st: st_obj}
                cur_tokens_l4 = t_st
            else:
                cur_map[st] = st_obj
                cur_tokens_l4 += t_st
            continue
        if cur_map:
            groups_l4.append(("+".join(cur_map.keys()), cur_map))
            cur_map = {}
            cur_tokens_l4 = 0
        base_meta_keys = {
            "structure": st,
            "fold_excluded": [],
            "contradictions": st_obj.get("contradictions", []),
            "slop_exclusions": st_obj.get("slop_exclusions", []),
            "audit_flags": st_obj.get("audit_flags", []),
        }

        def _sub_obj(recs_slice: list[dict[str, Any]], include_meta: bool, sname: str = st, bmeta: dict[str, Any] = base_meta_keys) -> dict[str, dict[str, Any]]:
            if include_meta:
                return {sname: {**bmeta, "records": recs_slice}}
            return {sname: {"structure": sname, "records": recs_slice, "fold_excluded": [], "contradictions": [], "slop_exclusions": [], "audit_flags": []}}

        if estimate_tokens(json.dumps(_sub_obj([], True), indent=1)) > group_budget_l4:
            raise BudgetObstruction(f"R07: L4 metadata alone exceeds budget for {st} (budget={group_budget_l4})")
        sub_idx = 0
        cur_recs: list[dict[str, Any]] = []
        include_meta = True
        for r in recs_st:
            cand = _sub_obj(cur_recs + [r], include_meta)
            t_cand = estimate_tokens(json.dumps(cand, indent=1))
            if t_cand > group_budget_l4:
                if cur_recs or include_meta:
                    groups_l4.append((f"{st}#{sub_idx}", _sub_obj(cur_recs, include_meta)))
                    sub_idx += 1
                    include_meta = False
                    cur_recs = []
                if estimate_tokens(json.dumps(_sub_obj([r], False), indent=1)) > group_budget_l4:
                    raise BudgetObstruction(
                        f"R07: single L4 record too large {st}:{r.get('id')} budget={group_budget_l4}"
                    )
                cur_recs = [r]
            else:
                cur_recs.append(r)
        if cur_recs or sub_idx == 0:
            groups_l4.append((f"{st}#{sub_idx}", _sub_obj(cur_recs, include_meta)))
    if cur_map or not groups_l4:
        groups_l4.append(("+".join(cur_map.keys()), cur_map))
    meta["l4_groups"] = [lbl for lbl, _ in groups_l4]
    l4_model = args.l4_model or (final_pool[0] if args.use_final_paid else l2_default)
    l4_pool = list(dict.fromkeys([l4_model, *final_pool, *models]))
    merged_core: list[dict[str, Any]] = []
    merged_l4: dict[str, Any] = {"core_invariants": [], "high_value_mechanisms": [], "cross_structure_contradictions": [], "open_decisions": []}
    used_l4 = l4_pool[0] if l4_pool else ""
    for gi, (_lbl_grp, grp_map) in enumerate(groups_l4):
        grp_records = [r for d in grp_map.values() for r in d.get("records", [])]
        _bad_grp, excerpts_grp = gather_l0_descent_excerpts(repo_root, grp_records, manifest_by_path, loader=loader)
        fixed_l4 = estimate_tokens(L4_SYSTEM) + estimate_tokens(l4_user_prompt(grp_map, [])) + max_output_tokens
        remaining_l4 = CONTEXT_TOKEN_LIMIT - fixed_l4
        if remaining_l4 < 0:
            remaining_l4 = 0
        group_ex_l4, _left_l4 = select_excerpt_group(excerpts_grp, remaining_l4)
        while group_ex_l4 and not prompt_fits(L4_SYSTEM, l4_user_prompt(grp_map, group_ex_l4), max_output_tokens):
            group_ex_l4.pop()
            _left_l4 += 1
        valid_parent_ids = {r.get("id") for r in grp_records if r.get("id")}

        def _make_l4_validator(vp=valid_parent_ids):
            def _v(obj):
                validate_l4(obj)
                for inv in obj.get("core_invariants", []):
                    if isinstance(inv, dict):
                        sts = inv.get("status") or []
                        if any(str(s).upper() in ("VERIFIED", "CORROBORATED") for s in sts):
                            inv["status"] = [s for s in sts if str(s).upper() not in ("VERIFIED", "CORROBORATED")]
                            res = inv.setdefault("residual", [])
                            if not any("R11" in str(x) for x in res):
                                res.append("R11: VERIFIED/CORROBORATED not permitted for L4 core_invariants")
                apply_citation_gate(obj.get("core_invariants", []), manifest_by_path, valid_parent_ids=vp)
            return _v

        used_l4, l4_obj_grp, _raw4, _content4 = call_with_failover(
            api_key=api_key,
            models=l4_pool,
            start_idx=0,
            system_prompt=L4_SYSTEM,
            user_prompt=l4_user_prompt(grp_map, group_ex_l4),
            validator=_make_l4_validator(),
            temperature=0.0,
            max_tokens=max_output_tokens,
        )
        for inv in l4_obj_grp.get("core_invariants", []):
            inv_copy = dict(inv)
            if len(groups_l4) > 1 and inv_copy.get("id"):
                inv_copy["id"] = f"G{gi}-" + str(inv_copy["id"])
            merged_core.append(inv_copy)
        if isinstance(l4_obj_grp.get("high_value_mechanisms", []), list):
            merged_l4["high_value_mechanisms"].extend(l4_obj_grp.get("high_value_mechanisms", []))
        if isinstance(l4_obj_grp.get("cross_structure_contradictions", []), list):
            merged_l4["cross_structure_contradictions"].extend(l4_obj_grp.get("cross_structure_contradictions", []))
        if isinstance(l4_obj_grp.get("open_decisions", []), list):
            merged_l4["open_decisions"].extend(l4_obj_grp.get("open_decisions", []))
    merged_l4["core_invariants"] = merged_core
    l4_obj = merged_l4
    meta["models"] = sorted(set(models + [m for ms in l2_models_used.values() for m in ms] + [used_l4]))
    write_distillation_outputs(run_dir, canonical_records, fold_receipts, l3_map, l4_obj, exclusions, meta)
    if args.wave == "0":
        write_wave0_calibration_report(repo_root, run_dir, canonical_records, fold_receipts, manifest_rows, l4_obj)
    print(f"L4 distillation/ written by {used_l4} -> {run_dir / 'distillation' / 'CORE_INVARIANTS.md'}")


def _atomic_write_json(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def cmd_archive(args: argparse.Namespace, repo_root: Path, moscow_root: Path) -> None:
    if not getattr(args, "out_dir", ""):
        raise ValueError("archive requires --out-dir pointing to a completed run directory")
    run_dir = Path(args.out_dir)
    if not run_dir.is_absolute():
        run_dir = repo_root / run_dir
    if not run_dir.is_dir():
        raise FileNotFoundError(f"Run directory not found: {run_dir}")
    if (run_dir / "INCOMPLETE.json").is_file():
        raise RuntimeError(f"M-02: refusing to archive incomplete run {run_dir} (INCOMPLETE.json present)")
    dist_dir = run_dir / "distillation"
    for req in ("freeze.json", "core_invariants.json", "source_manifest.json"):
        if not (dist_dir / req).is_file():
            raise FileNotFoundError(f"M-02: refusing to archive {run_dir}; missing distillation/{req}")
    ci = json.loads((dist_dir / "core_invariants.json").read_text(encoding="utf-8"))
    meta = ci.get("meta") or {}
    if not archive_gate_admitted(meta.get("run_completeness"), meta.get("stop_after")):
        raise RuntimeError(
            f"M-02: refusing to archive {run_dir}; require run_completeness='FULL' and stop_after='l4', got {meta.get('run_completeness')!r}/{meta.get('stop_after')!r}"
        )
    if not W_RUN_ARCHIVE_AUTHORIZED or not any(
        w_run_archive_authorized(path) for path in W_RUN_ALLOWED_ARCHIVE
    ):
        raise RuntimeError("Complete is not Authorized")
    manifest_rows = json.loads((dist_dir / "source_manifest.json").read_text(encoding="utf-8"))
    moscow_prefix = "experiments/anomalon/omega_engine_moscow/"
    archive_base = moscow_root / "_archive" / run_dir.name
    plan_items: list[dict[str, Any]] = []
    for row in manifest_rows:
        rel = str(row.get("path", "")).replace("\\", "/")
        expected_sha = str(row.get("sha256", ""))
        if row.get("origin_is_extra_root") or not rel.startswith(moscow_prefix):
            plan_items.append({
                "original_path": rel,
                "archive_path": "",
                "sha256": expected_sha,
                "bytes": int(row.get("bytes", 0) or 0),
                "status": "SKIPPED_EXTRA_ROOT",
            })
            continue
        moscow_rel = rel[len(moscow_prefix):]
        src = repo_root / rel
        dst = archive_base / moscow_rel
        dst_rel = dst.relative_to(repo_root).as_posix()
        if src.is_file():
            actual_sha = sha256_bytes(src.read_bytes())
            if actual_sha != expected_sha:
                raise RuntimeError(f"M-02: SHA-256 mismatch for {rel}: expected {expected_sha}, got {actual_sha}")
            plan_items.append({
                "original_path": rel,
                "archive_path": dst_rel,
                "sha256": expected_sha,
                "bytes": src.stat().st_size,
                "status": "ARCHIVE_MOVE",
            })
        elif dst.is_file() and sha256_bytes(dst.read_bytes()) == expected_sha:
            plan_items.append({
                "original_path": rel,
                "archive_path": dst_rel,
                "sha256": expected_sha,
                "bytes": dst.stat().st_size,
                "status": "ALREADY_ARCHIVED",
            })
        else:
            raise FileNotFoundError(f"M-02: source file missing on disk and not in _archive: {rel}")

    to_move = [x for x in plan_items if x["status"] == "ARCHIVE_MOVE"]
    skipped = [x for x in plan_items if x["status"] == "SKIPPED_EXTRA_ROOT"]
    if not getattr(args, "apply", False):
        print(f"Archive DRY-RUN for {run_dir.name}: would_move={len(to_move)}, skipped_extra_root={len(skipped)}, already_archived={len(plan_items) - len(to_move) - len(skipped)} -> {archive_base}")
        return

    for item in plan_items:
        if item["status"] != "ARCHIVE_MOVE":
            continue
        src = repo_root / item["original_path"]
        dst = repo_root / item["archive_path"]
        dst.parent.mkdir(parents=True, exist_ok=True)
        raw = src.read_bytes()
        if sha256_bytes(raw) != item["sha256"]:
            raise RuntimeError(f"M-02: source changed during archive: {item['original_path']}")
        dst.write_bytes(raw)
        if sha256_bytes(dst.read_bytes()) != item["sha256"]:
            raise RuntimeError(f"M-02: archive verification failed for {item['archive_path']}")
        src.unlink()
        item["status"] = "ARCHIVED"

    _atomic_write_json(dist_dir / "archive_manifest.json", {
        "authority_effect": "None",
        "run_id": run_dir.name,
        "archive_root": archive_base.relative_to(repo_root).as_posix(),
        "items": plan_items,
    })
    print(f"Archived {len(to_move)} file(s) (skipped_extra_root={len(skipped)}) -> {archive_base}")


def cmd_restore(args: argparse.Namespace, repo_root: Path, moscow_root: Path) -> None:
    if not getattr(args, "out_dir", ""):
        raise ValueError("restore requires --out-dir pointing to a run directory with distillation/archive_manifest.json")
    run_dir = Path(args.out_dir)
    if not run_dir.is_absolute():
        run_dir = repo_root / run_dir
    am_path = run_dir / "distillation" / "archive_manifest.json"
    if not am_path.is_file():
        raise FileNotFoundError(f"M-02: archive_manifest.json not found in {run_dir / 'distillation'}")
    am = json.loads(am_path.read_text(encoding="utf-8"))
    items = [x for x in am.get("items", []) if x.get("archive_path")]
    if not getattr(args, "apply", False):
        print(f"Restore DRY-RUN for {run_dir.name}: would_restore={len(items)} file(s)")
        return
    restored = 0
    for item in items:
        src = repo_root / item["archive_path"]
        dst = repo_root / item["original_path"]
        expected_sha = item["sha256"]
        if not src.is_file():
            if dst.is_file() and sha256_bytes(dst.read_bytes()) == expected_sha:
                continue
            raise FileNotFoundError(f"M-02: archived file missing: {item['archive_path']}")
        raw = src.read_bytes()
        if sha256_bytes(raw) != expected_sha:
            raise RuntimeError(f"M-02: archived file SHA-256 mismatch: {item['archive_path']}")
        if dst.is_file() and sha256_bytes(dst.read_bytes()) != expected_sha:
            raise RuntimeError(f"M-02: destination already exists with different content: {item['original_path']}")
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(raw)
        if sha256_bytes(dst.read_bytes()) != expected_sha:
            raise RuntimeError(f"M-02: restored file SHA-256 verification failed: {item['original_path']}")
        src.unlink()
        restored += 1
    archive_base = repo_root / am.get("archive_root", "")
    if archive_base.is_dir():
        for dp, dn, fn in os.walk(archive_base, topdown=False):
            dp_p = Path(dp)
            if not any(dp_p.iterdir()):
                dp_p.rmdir()
    print(f"Restored {restored} file(s) from {am.get('archive_root')}")


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description=f"Matryoshka-doll {RUNNER_VERSION} invariant distiller")
    p.add_argument("cmd", choices=["plan", "smoke", "run", "archive", "restore"], help="Action to execute")
    p.add_argument("--apply", action="store_true", help="Apply filesystem move for archive/restore (default is dry-run)")
    p.add_argument("--wave", default="1", choices=["0", "1", "2", "3", "all", "custom"])
    p.add_argument("--structures", default=",".join(WAVE_PRESETS["1"]), help="Used when --wave custom")
    p.add_argument("--relations", default="defines", help="Comma-separated relations")
    p.add_argument("--extensions", default=".md", help="Comma-separated extensions")
    p.add_argument("--extra-roots", default="", help="Comma-separated repo-relative extra roots")
    p.add_argument("--stop-after", default="l4", choices=["l0", "l1", "l2", "l3", "l4"], help="Ablation stop layer")
    p.add_argument("--no-snapshot-dirty", action="store_true", help="Skip copying dirty worktree files to snapshots/")
    p.add_argument("--max-batch-tokens", type=int, default=24000)
    p.add_argument("--max-fold-tokens", type=int, default=24000)
    p.add_argument("--max-output-tokens", type=int, default=8192)
    p.add_argument("--max-file-bytes", type=int, default=65536)
    p.add_argument("--max-batches", type=int, default=0)
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--models", nargs="+", default=DEFAULT_FREE_MODELS)
    p.add_argument("--final-models", nargs="+", default=HELD_OUT_FINAL_MODELS)
    p.add_argument("--use-final-paid", action="store_true")
    p.add_argument("--l2-model", default="")
    p.add_argument("--l3-model", default="")
    p.add_argument("--l4-model", default="")
    p.add_argument("--out-dir", default="")
    p.add_argument("--max-context-tokens", type=int, default=64000)
    p.add_argument("--lineage-map", default="")
    p.add_argument("--max-fold-calls", type=int, default=40)
    return p.parse_args()


def main() -> int:
    args = parse_args()
    repo_root = find_repo_root(Path(__file__))
    moscow_root = repo_root / "experiments" / "anomalon" / "omega_engine_moscow"
    if args.cmd == "plan":
        cmd_plan(args, repo_root, moscow_root)
        return 0
    if args.cmd == "archive":
        cmd_archive(args, repo_root, moscow_root)
        return 0
    if args.cmd == "restore":
        cmd_restore(args, repo_root, moscow_root)
        return 0
    env = load_dotenv(repo_root / ".env")
    api_key = env.get("OPENROUTER_API_KEY", "").strip()
    if args.cmd == "run" and getattr(args, "stop_after", None) == "l0":
        cmd_run(args, repo_root, moscow_root, api_key or "")
        return 0
    if not api_key:
        print("ERROR: OPENROUTER_API_KEY not found in environment or .env", file=sys.stderr)
        return 1
    if args.cmd == "smoke":
        cmd_smoke(args, api_key)
        return 0
    cmd_run(args, repo_root, moscow_root, api_key)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

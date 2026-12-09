"""Turn a documented lock into a sha256 comparison that can actually refuse.

Two runbooks declare a chapter locked:

    ## 13. Anomalon residual ledger -- LOCKED
    **Locked for the next review.**

No test, hook, gate or script parses either file. On 2026-08-31 the next change
edited two rows of that chapter and nothing objected; a human reviewer caught
it. A lock that nothing reads is a comment.

## What is compared

The bytes of a named section, not of the whole file. A chapter can be locked
while the document around it stays editable, which is the only form of lock
anyone would actually keep.

## Why normalized newlines

Hashing raw bytes would make the lock go red on a Windows checkout while
four-host parity stayed green, because git materialises text with host-specific
newlines. `sync_cross_host_skills.canonical_file_bytes` already normalises
CRLF to LF for exactly this reason, and `_hash_material` is the estate's
existing implementation of it. Reused rather than rewritten: this repository
already carries three unwired hashing implementations, and a fourth would not
help.

## The unlock protocol has two properties, and both are checked

1. The section changed and no `UNLOCK:<lock_id>` appears in the pushed range
   -> refuse.
2. An `UNLOCK:<lock_id>` appears but the manifest still records the old digest
   -> refuse. **You may not unlock without re-locking.** Without this, one
   token would turn the lock off permanently, which is how a bypass becomes the
   norm.

`relock` exists to record a new digest, and is deliberately narrow: it takes one
`--lock-id`, has no `--all`, and is invoked by no hook and no workflow. The
estate settled this argument when it declined to wire
`skill_budget_census.render_baseline` to a `--update` flag -- a check that can
rewrite its own expectations is not a check. `verify` never writes.

## CI checks the stronger half

`merge-to-main.yml` checks out at `fetch-depth: 2`, so a merge commit's branch
messages are absent and the token cannot be read there; the workflow's own cost
comment forbids deepening a 540 MB checkout. So CI verifies the state invariant
instead -- the manifest digest must equal the on-disk digest -- which is
message-independent and therefore cannot be bypassed by a token at all. The
token check exists to make a human notice at push time.

`AuthorityEffect: None`. Refusing a push is not a promotion, and a green run
certifies nothing beyond the comparison it performed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path
from typing import Any, NamedTuple, Sequence

from anomalon.omega_engine.operations.domain.packaging.constants import (
    CANONICAL_LF_HASH_MODE,
    EXACT_RAW_HASH_MODE,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.git_utils import _hash_material

LOCK_MANIFEST = Path(".agents") / "locks" / "content_locks.json"
MANIFEST_SCHEMA = "anomalon.skill_garden.content_lock.v1"
UNLOCK_PREFIX = "UNLOCK:"

_ATX_HEADING = re.compile(r"^(#{1,6})\s+\S")


class LockFinding(NamedTuple):
    lock_id: str
    code: str
    path: str
    message: str

    def render(self) -> str:
        return f"[{self.code}] {self.lock_id} ({self.path}): {self.message}"


class ContentLockError(RuntimeError):
    """The manifest itself is unusable. Distinct from a lock being violated."""


def repo_root_from(start: Path | None = None) -> Path:
    here = (start or Path.cwd()).resolve()
    for candidate in [here, *here.parents]:
        if (candidate / ".git").exists() and (candidate / ".agents").is_dir():
            return candidate
    raise ContentLockError(f"no repository root above {here}")


def load_locks(repo_root: Path) -> list[dict[str, Any]]:
    manifest = repo_root / LOCK_MANIFEST
    if not manifest.is_file():
        return []
    try:
        payload = json.loads(manifest.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as err:
        raise ContentLockError(f"cannot read {manifest}: {err}") from err
    if not isinstance(payload, dict) or not isinstance(payload.get("locks"), list):
        raise ContentLockError(f"{manifest} must be an object with a 'locks' array")
    return payload["locks"]


def extract_section(text: str, start_marker: str, end_marker: str | None) -> str | None:
    """The named section, from its marker line to its terminator.

    With no explicit `end_marker`, a section runs to the next ATX heading of
    equal or higher level, or to end of file. That is what "this chapter" means
    to a reader, so it is what the lock should cover.
    """
    lines = text.splitlines(keepends=True)
    try:
        start = next(
            index for index, line in enumerate(lines) if line.strip() == start_marker.strip()
        )
    except StopIteration:
        return None

    if end_marker:
        for index in range(start + 1, len(lines)):
            if lines[index].strip() == end_marker.strip():
                return "".join(lines[start:index])
        return None

    opening = _ATX_HEADING.match(lines[start])
    level = len(opening.group(1)) if opening else 6
    for index in range(start + 1, len(lines)):
        heading = _ATX_HEADING.match(lines[index])
        if heading and len(heading.group(1)) <= level:
            return "".join(lines[start:index])
    return "".join(lines[start:])


def section_digest(repo_root: Path, lock: dict[str, Any]) -> tuple[int, str] | None:
    """(byte_length, sha256) of the locked section, or None if absent."""
    target = repo_root / lock["path"]
    if not target.is_file():
        return None
    section = lock.get("section") or {}
    # Bytes, not read_text: universal-newline translation would normalise CRLF
    # before hash_mode could decide, leaving that field unable to change any
    # outcome. A declared field no code can act on is precisely the defect this
    # gate exists to end, and it would make the CanonicalLF choice look
    # protective while protecting nothing.
    body = extract_section(
        target.read_bytes().decode("utf-8", errors="replace"),
        section.get("start", ""),
        section.get("end"),
    )
    if body is None:
        return None
    mode = lock.get("hash_mode", CANONICAL_LF_HASH_MODE)
    material = _hash_material(body.encode("utf-8"), mode)
    return len(material), hashlib.sha256(material).hexdigest()


def _path_is_safe(repo_root: Path, relative: str) -> bool:
    if not relative or Path(relative).is_absolute() or ".." in Path(relative).parts:
        return False
    target = repo_root / relative
    try:
        target.resolve().relative_to(repo_root.resolve())
    except ValueError:
        return False
    return not any(part for part in target.parts if part == "..")


def _append_unknown_unlocks(
    findings: list[LockFinding], unlocked: frozenset[str], known: set[object]
) -> None:
    for token in sorted(unlocked - known):
        findings.append(
            LockFinding(
                token,
                "LOCK_UNKNOWN_TOKEN",
                "",
                "an UNLOCK token names no lock in the manifest; check the spelling, "
                "because a mistyped token silently fails to unlock and then blocks",
            )
        )


def _lock_shape_finding(repo_root: Path, lock: dict, lock_id: str, relative: str) -> LockFinding | None:
    if not lock_id or not relative:
        return LockFinding(lock_id or "<unnamed>", "LOCK_MANIFEST_MALFORMED", relative,
                           "every lock needs a lock_id and a path")
    if lock.get("hash_mode") not in (CANONICAL_LF_HASH_MODE, EXACT_RAW_HASH_MODE):
        return LockFinding(lock_id, "LOCK_MANIFEST_MALFORMED", relative,
                           f"hash_mode must be one of "
                           f"{CANONICAL_LF_HASH_MODE!r} or {EXACT_RAW_HASH_MODE!r}")
    if not _path_is_safe(repo_root, relative):
        return LockFinding(lock_id, "LOCK_PATH_UNSAFE", relative,
                           "path escapes the repository root")
    if not (repo_root / relative).is_file():
        return LockFinding(lock_id, "LOCK_FILE_MISSING", relative,
                           "the locked file does not exist")
    return None


def _append_measured_lock(
    findings: list[LockFinding],
    repo_root: Path,
    lock: dict,
    lock_id: str,
    relative: str,
    unlocked: frozenset[str],
) -> None:
    measured = section_digest(repo_root, lock)
    if measured is None:
        findings.append(
            LockFinding(lock_id, "LOCK_SECTION_MISSING", relative,
                        f"section marker {lock.get('section', {}).get('start')!r} "
                        "was not found; a locked chapter may not be renamed or "
                        "removed under its own lock")
        )
        return
    _append_digest_findings(findings, lock, lock_id, relative, measured, unlocked)


def _append_digest_findings(
    findings: list[LockFinding],
    lock: dict,
    lock_id: str,
    relative: str,
    measured: tuple[int, str],
    unlocked: frozenset[str],
) -> None:
    length, digest = measured
    recorded_digest = str(lock.get("sha256") or "")
    recorded_length = lock.get("byte_length")
    if digest == recorded_digest:
        # Unchanged. An UNLOCK token here is harmless but pointless.
        if isinstance(recorded_length, int) and length != recorded_length:
            findings.append(
                LockFinding(lock_id, "LOCK_SECTION_LENGTH", relative,
                            f"digest matches but byte_length does not "
                            f"({length} on disk, {recorded_length} recorded); "
                            "the manifest disagrees with itself")
            )
        return
    if lock_id not in unlocked:
        findings.append(
            LockFinding(lock_id, "LOCK_SECTION_HASH", relative,
                        f"the locked section changed. Recorded "
                        f"{recorded_digest[:16]}..., found {digest[:16]}.... "
                        f"Revert it, or add '{UNLOCK_PREFIX}{lock_id}' to the "
                        "commit message and re-lock with `relock`")
        )
        return
    findings.append(
        LockFinding(lock_id, "LOCK_SECTION_HASH", relative,
                    f"'{UNLOCK_PREFIX}{lock_id}' was given, but the manifest still "
                    f"records the old digest {recorded_digest[:16]}.... You may not "
                    "unlock without re-locking: run `relock --lock-id "
                    f"{lock_id}` and commit the manifest")
    )


def verify_locks(
    repo_root: Path, *, unlocked: frozenset[str] = frozenset()
) -> list[LockFinding]:
    findings: list[LockFinding] = []
    locks = load_locks(repo_root)
    known = {lock.get("lock_id", "") for lock in locks}
    _append_unknown_unlocks(findings, unlocked, known)
    for lock in locks:
        lock_id = str(lock.get("lock_id") or "")
        relative = str(lock.get("path") or "")
        shape = _lock_shape_finding(repo_root, lock, lock_id, relative)
        if shape is not None:
            findings.append(shape)
            continue
        _append_measured_lock(findings, repo_root, lock, lock_id, relative, unlocked)
    return findings


def unlock_tokens_in_range(repo_root: Path, rev_range: str) -> frozenset[str]:
    """`UNLOCK:<lock_id>` tokens in the commit messages of a revision range."""
    try:
        completed = subprocess.run(
            ["git", "log", "--format=%B", rev_range],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            check=False,
        )
    except OSError:
        return frozenset()
    if completed.returncode != 0:
        return frozenset()
    return frozenset(
        match.group(1)
        for match in re.finditer(
            re.escape(UNLOCK_PREFIX) + r"\s*([A-Za-z0-9._-]+)", completed.stdout
        )
    )


def relock(repo_root: Path, lock_id: str) -> dict[str, Any]:
    """Record the current digest for one lock. Never called by a hook or CI."""
    manifest_path = repo_root / LOCK_MANIFEST
    payload = json.loads(manifest_path.read_text(encoding="utf-8"))
    for lock in payload["locks"]:
        if lock.get("lock_id") != lock_id:
            continue
        measured = section_digest(repo_root, lock)
        if measured is None:
            raise ContentLockError(f"cannot measure section for {lock_id}")
        before = lock.get("sha256")
        lock["byte_length"], lock["sha256"] = measured
        manifest_path.write_text(
            json.dumps(payload, indent=2, ensure_ascii=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        return {"lock_id": lock_id, "was": before, "now": lock["sha256"]}
    raise ContentLockError(f"no lock named {lock_id!r} in {manifest_path}")


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify documented content locks.")
    sub = parser.add_subparsers(dest="command", required=True)

    verify = sub.add_parser("verify", help="compare each locked section to its digest")
    verify.add_argument("--repo-root", default=None)
    verify.add_argument(
        "--range",
        dest="rev_range",
        default=None,
        help="revision range whose commit messages may carry UNLOCK tokens",
    )
    verify.add_argument(
        "--no-range",
        action="store_true",
        help="ignore commit messages; compare state only (what CI does)",
    )

    again = sub.add_parser("relock", help="record the current digest for one lock")
    again.add_argument("--repo-root", default=None)
    again.add_argument("--lock-id", required=True)

    args = parser.parse_args(list(argv) if argv is not None else None)
    root = Path(args.repo_root).resolve() if args.repo_root else repo_root_from()

    if args.command == "relock":
        result = relock(root, args.lock_id)
        print(f"relocked {result['lock_id']}")
        print(f"  was {result['was']}")
        print(f"  now {result['now']}")
        return 0

    unlocked: frozenset[str] = frozenset()
    if not args.no_range and args.rev_range:
        unlocked = unlock_tokens_in_range(root, args.rev_range)

    locks = load_locks(root)
    findings = verify_locks(root, unlocked=unlocked)

    print(f"=== CONTENT LOCKS ({len(locks)} locked sections) ===")
    if unlocked:
        print(f"unlock tokens in range: {sorted(unlocked)}")
    for finding in findings:
        print("  " + finding.render())
    if findings:
        print()
        print(f"REFUSED: {len(findings)} finding(s). AuthorityEffect: None.")
        return 1
    print("PASS: every locked section matches its recorded digest.")
    print("AuthorityEffect: None.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

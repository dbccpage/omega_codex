"""Independent offline replay for standalone Woland command fixtures."""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
import re
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[10]
BIN_ENV = ("PATH", "SYSTEMROOT", "WINDIR", "PATHEXT", "COMSPEC")


def wire(value, *, sort=False):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), sort_keys=sort,
                      allow_nan=False).encode("utf-8")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def content_id(domain, data):
    return "op_" + sha(domain.encode("ascii") + b"\n" + data + b"\n")


def success(row, **fields):
    return {"ok": True, "row": row, "authority_effect": "None", "authorized_by": None,
            "historical_rows_updated": False, "socket_opened": False, "env_read": False,
            "prompt_template_loaded": False, "model_called": False,
            "cross_version_mining_equivalence": False, "next_w_1": "OPEN", **fields}


def refused(error):
    return {"ok": False, "error": error, "row": None}


@dataclass(frozen=True)
class Case:
    label: str
    version: str
    cmd: str
    body: object
    reply: dict
    exit: int = 0

    def observation(self, code, payload):
        return {"label": self.label, "version": self.version,
                "input_sha256": sha(wire({"cmd": self.cmd, "body": self.body})),
                "reply_id": content_id("woland-connect-reply", wire(payload, sort=True)),
                "exit": code, "payload": payload}

    def expected(self):
        return self.observation(self.exit, self.reply)


def compare(case, got, validate):
    # Encoding preserves bool/int/null distinctions recursively, including missing keys.
    if not isinstance(got, dict):
        return [f"{case.label}: malformed observation"]
    problems = []
    if wire(got, sort=True) != wire(case.expected(), sort=True):
        problems.append(f"{case.label}: full reply or envelope differs")
    payload = got.get("payload")
    if not isinstance(payload, dict):
        return problems + [f"{case.label}: malformed payload"]
    if got.get("reply_id") != content_id("woland-connect-reply", wire(payload, sort=True)):
        problems.append(f"{case.label}: reply digest differs")
    problems.extend(validate(case, payload))
    return problems


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, env={**os.environ, "GIT_NO_LAZY_FETCH": "1"},
                          capture_output=True, check=True).stdout


def crate(version):
    return ROOT / "src/rust/omega_engine" / f"woland_{version}"


def source_digest(version, revision=None):
    base = crate(version)
    prefix = base.relative_to(ROOT).as_posix()
    if revision is None:
        sources = sorted(path.relative_to(ROOT).as_posix() for path in (base / "src").rglob("*.rs"))
    else:
        if not isinstance(revision, str) or not re.fullmatch("[0-9a-f]{40}", revision):
            raise ValueError("invalid source revision")
        if git("cat-file", "-t", revision).strip() != b"commit":
            raise ValueError("source revision is not a commit")
        listing = git("ls-tree", "-rz", "--name-only", revision, "--", prefix + "/src")
        sources = sorted(path.decode("utf-8") for path in listing.split(b"\0") if path.endswith(b".rs"))
    if not sources:
        raise ValueError(f"{version} has no Rust source at {revision}")
    digest = hashlib.sha256()
    for relative in [prefix + "/Cargo.toml", prefix + "/Cargo.lock", *sources]:
        raw = (ROOT / relative).read_bytes() if revision is None else git("show", f"{revision}:{relative}")
        raw = raw.replace(b"\r\n", b"\n")
        if b"\r" in raw:
            raise ValueError(f"bare CR in {relative}")
        digest.update(relative.encode() + b"\0" + raw + b"\0")
    return digest.hexdigest()


def check_sources(pins, versions):
    if not isinstance(pins, dict) or set(pins) != set(versions):
        raise ValueError("source version set differs")
    for version in versions:
        pin = pins[version]
        if set(pin) != {"revision", "sha256"}:
            raise ValueError(f"{version} source key set differs")
        current = source_digest(version)
        if current != pin["sha256"] or current != source_digest(version, pin["revision"]):
            raise ValueError(f"{version} source bytes differ")


def check_rows(cases, rows, validate):
    if not isinstance(rows, list) or len(cases) != len(rows):
        raise ValueError("case count differs")
    problems = [problem for case, got in zip(cases, rows) for problem in compare(case, got, validate)]
    if problems:
        raise ValueError("\n".join(problems))


def build(versions):
    binaries = {}
    for version in versions:
        name = f"woland_{version}"
        result = subprocess.run(
            ["cargo", "build", "--offline", "--locked", "--bin", name, "--message-format=json",
             "--manifest-path", str(crate(version) / "Cargo.toml")],
            cwd=ROOT, capture_output=True,
        )
        if result.returncode:
            raise ValueError((result.stderr + result.stdout).decode(errors="replace"))
        artifacts = [json.loads(line) for line in result.stdout.splitlines()]
        executables = [item["executable"] for item in artifacts
                       if item["reason"] == "compiler-artifact" and item["target"]["name"] == name
                       and "bin" in item["target"]["kind"] and item.get("executable")]
        if len(executables) != 1:
            raise ValueError(f"Cargo reported {len(executables)} executables for {name}")
        binaries[version] = Path(executables[0])
    return binaries


def execute(cases, validate):
    versions = sorted({case.version for case in cases})
    binaries = build(versions)
    env = {key: os.environ[key] for key in BIN_ENV if key in os.environ}
    rows = []
    with tempfile.TemporaryDirectory(prefix="woland-replay-") as directory:
        for case in cases:
            result = subprocess.run([str(binaries[case.version])], input=wire({"cmd": case.cmd, "body": case.body}),
                                    cwd=directory, env=env, capture_output=True, timeout=90)
            if result.stderr:
                raise ValueError(f"{case.label}: executable wrote stderr")
            payload = json.loads(result.stdout.decode("utf-8"))
            rows.append(case.observation(result.returncode, payload))
    check_rows(cases, rows, validate)
    return rows


def self_test(version, positive, negative, mutate, validate):
    good = positive.expected()
    if compare(positive, good, validate):
        raise ValueError("valid self-test control was rejected")
    changed = copy.deepcopy(good)
    mutate(changed["payload"])
    absent = negative.expected()
    absent["payload"] = {**absent["payload"], "row": {"id": None}}
    for case, damaged in [(positive, changed), (negative, absent)]:
        if not compare(case, damaged, validate):
            raise ValueError(f"{case.label}: substituted observation survived")
        damaged["reply_id"] = content_id("woland-connect-reply", wire(damaged["payload"], sort=True))
        if not compare(case, damaged, validate):
            raise ValueError(f"{case.label}: substituted payload with fresh digest survived")
    try:
        source_digest(version, "1" * 40)
    except (ValueError, subprocess.CalledProcessError):
        return
    raise ValueError("nonexistent source revision was accepted")


def run(here, version, make_cases, validate, self_cases, profile="offline", profiles=("offline",)):
    parser = argparse.ArgumentParser()
    modes = parser.add_mutually_exclusive_group()
    for name in ("self-test", "check-live", "record"):
        modes.add_argument("--" + name, action="store_true")
    parser.add_argument("--revision", action="append", default=[], metavar="VERSION=COMMIT")
    parser.add_argument("--require-profile", choices=profiles)
    args = parser.parse_args()
    path = Path(here).resolve().with_name("connect_manifest.json")
    try:
        if args.require_profile is not None and args.require_profile != profile:
            raise ValueError(f"required profile {args.require_profile}, found {profile}")
        if args.self_test:
            self_test(version, *self_cases(), validate)
            print(f"{version} self-test PASS: altered payload, non-null absent row, bogus source revision")
            return
        cases = make_cases(profile)
        versions = sorted({case.version for case in cases})
        if args.record:
            revisions = dict(value.split("=", 1) for value in args.revision)
            if set(revisions) != set(versions):
                raise ValueError("supply one source revision per executed crate")
            pins = {v: {"revision": revisions[v], "sha256": source_digest(v)} for v in versions}
            check_sources(pins, versions)
        elif not args.check_live:
            manifest = json.loads(path.read_text(encoding="utf-8"))
            if set(manifest) != {"version", "profile", "sources", "calls"} or manifest["version"] != version:
                raise ValueError("manifest schema or version differs")
            if manifest["profile"] not in profiles:
                raise ValueError("unknown recorded toolchain profile")
            check_sources(manifest["sources"], versions)
            check_rows(make_cases(manifest["profile"]), manifest["calls"], validate)
        rows = execute(cases, validate)
        if args.record:
            doc = {"version": version, "profile": profile, "sources": pins, "calls": rows}
            path.write_text(json.dumps(doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
        print(f"{version} live replay PASS: {len(rows)} calls, profile {profile}, binaries {', '.join(versions)}")
    except (KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError) as exc:
        raise SystemExit(str(exc)) from exc

"""Production lane P1 for ``anomalon_web``: impact selection and the product checks.

AuthorityEffect: None.

The web app imports code outside its own directory, and its tests read engine
files outside it. A directory filter therefore misses changes that alter the
build or the tests. This module computes the app's external dependencies
within a declared grammar. It does not claim the result is the complete
dependency set of the build; it claims that every dependency written in a
supported form is found, and that every unsupported form it can detect is
refused rather than ignored.

Supported (found and followed):

- static ``import``/``export ... from``/``import("lit")``/``require("lit")``
  with a relative or ``@/`` specifier, followed transitively through external
  files (``lib/local-runner.ts`` reaching
  ``omega_engine_woland/infrastructure/providers/`` is the case in point);
- CSS ``@import`` and ``url()`` with a relative path;
- a filesystem read (``readFileSync``, ``readdirSync``, ``existsSync`` and
  the like) whose arguments contain a string literal starting ``../``;
- in ``scripts/`` and ``tests/``, every string literal naming an existing
  repository path (the engine fixtures the sync script copies and the tests
  compare), recorded as ``tests``.

Refused (listed as unresolved, which fails the gate):

- an escaping relative specifier or ``../`` read that does not resolve;
- a computed ``import(...)`` or ``require(...)`` in app sources outside
  ``scripts/`` and ``tests/``, or in any external source the closure reaches;
- a filesystem read in an external source that does not resolve, or that
  leaves the repository;
- any ``tsconfig.json`` path alias other than ``@/*`` -> ``./*``, or an
  unreadable ``tsconfig.json``.

Not detected (assumed inside the app): a filesystem path built without any
``../`` literal, for example ``join(process.cwd(), "local_data")``. Package
specifiers are pinned by ``package-lock.json`` inside the app.

The result is committed as ``web_dependencies.json`` in the app, which the
Vercel skip rule and the fast gate both read. The fast gate recomputes it and
refuses a stale manifest. Routing recomputes it too (``manifest_is_current``),
so a stale or unresolved manifest selects P1 instead of being trusted to
decide whether P1 runs.

``check_web`` runs the product checks: Next type generation, ``tsc``, lint,
``node --test``, hub validation, and a hub rebuild that must reproduce the
committed pages byte for byte. A missing ``node_modules`` fails; it is never
treated as a pass.

``release_e2e_problems`` is the release lane (P3): a production build with
dummy Clerk keys (there is no auth bypass), ``next start`` on a local port,
and the Playwright suite in ``tests/e2e/workbench.e2e.mjs`` against it.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field
from pathlib import Path

WEB_ROOT = "omega_engine_applications/anomalon_web"
MANIFEST = f"{WEB_ROOT}/web_dependencies.json"
MANIFEST_SCHEMA = "anomalon_web.dependencies.v1"
GENERATOR = "python -m anomalon.omega_engine.operations.use_cases.cicd.pr_fast_gate --write-web-deps"
SOURCE_SUFFIXES = (".ts", ".tsx", ".mts", ".js", ".jsx", ".mjs", ".cjs")
CSS_SUFFIXES = (".css",)
RESOLVE_SUFFIXES = ("", ".ts", ".tsx", ".mts", ".js", ".jsx", ".mjs", ".cjs", ".json",
                    "/index.ts", "/index.tsx", "/index.js", "/index.mjs")
SKIP_DIRS = frozenset({"node_modules", ".next", "public", "test-results", "playwright-report"})
LITERAL_DIRS = ("scripts", "tests")
#: Files whose change re-selects P1 even though nothing imports them.
WEB_CI_FILES = (".github/workflows/pr-fast.yml",
                "anomalon/omega_engine/operations/use_cases/cicd/web_gate.py",
                "anomalon/omega_engine/operations/use_cases/cicd/pr_fast_gate.py")
WEB_TIMEOUT_SECONDS = 600
#: Dummy Clerk keys from the E2E suite's own header: "clerk.example.com$" in base64.
E2E_ENV = {"NEXT_PUBLIC_CLERK_PUBLISHABLE_KEY": "pk_test_Y2xlcmsuZXhhbXBsZS5jb20k",
           "CLERK_SECRET_KEY": "sk_test_dummy", "NEXT_TELEMETRY_DISABLED": "1"}
E2E_PORT = 3100
#: Ceiling on server start-up; readiness is polled, so a fast machine never waits for it.
E2E_START_CEILING_SECONDS = 180
IMPORT = re.compile(
    r"""(?:\bimport\s*(?:[\w*{}\s,]+?\s*from\s*)?|\bexport\s*[\w*{}\s,]+?\s*from\s*|"""
    r"""\bimport\s*\(\s*|\brequire\s*\(\s*)["']([^"']+)["']"""
)
CSS_IMPORT = re.compile(r"""@import\s+(?:url\()?\s*["']([^"']+)["']|url\(\s*["']?([^"')\s]+)["']?\s*\)""")
COMPUTED_IMPORT = re.compile(r"""\b(?:import|require)\s*\(\s*(?!["'])(?=\S)""")
FS_READ = re.compile(
    r"""\b(?:readFileSync|readFile|createReadStream|readdirSync|readdir|openSync|statSync|lstatSync|existsSync)"""
    r"""\s*\(([^;]{0,300})"""
)
PARENT_LITERAL = re.compile(r"""["'`](\.\./[^"'`]*)["'`]""")
SUPPORTED_ALIASES = {"@/*": ["./*"]}
REPO_LITERAL = re.compile(r"""["'`](omega_[a-z0-9_]+/[^"'`\s:$]*)""")


@dataclass
class WebDependencies:
    build: list[str] = field(default_factory=list)
    tests: list[str] = field(default_factory=list)
    unresolved: list[str] = field(default_factory=list)

    def as_manifest(self) -> dict:
        return {"schema": MANIFEST_SCHEMA, "authority_effect": "None", "generator": GENERATOR,
                "build": self.build, "tests": self.tests}


def _sources(app: Path, suffixes: tuple[str, ...] = SOURCE_SUFFIXES) -> Iterable[Path]:
    for path in sorted(app.rglob("*")):
        rel = path.relative_to(app).parts
        if path.is_file() and path.suffix in suffixes and not SKIP_DIRS.intersection(rel):
            yield path


def _alias_problems(app: Path) -> list[str]:
    config = app / "tsconfig.json"
    if not config.is_file():
        return []
    try:
        paths = json.loads(config.read_text(encoding="utf-8")).get("compilerOptions", {}).get("paths", {})
    except ValueError as error:
        return [f"{WEB_ROOT}/tsconfig.json: unreadable ({error}); path aliases cannot be checked"]
    return [f"{WEB_ROOT}/tsconfig.json: path alias {key} -> {value} is outside the supported grammar"
            for key, value in sorted(paths.items()) if SUPPORTED_ALIASES.get(key) != value]


def _resolve(base: Path, spec: str) -> Path | None:
    for suffix in RESOLVE_SUFFIXES:
        candidate = (base / (spec + suffix)).resolve()
        if candidate.is_file():
            return candidate
    return None


def _specifiers(path: Path) -> list[str]:
    text = path.read_text(encoding="utf-8", errors="replace")
    if path.suffix in CSS_SUFFIXES:
        return [a or b for a, b in CSS_IMPORT.findall(text)]
    return IMPORT.findall(text)


def _is_build_source(app: Path, path: Path) -> bool:
    return path.is_relative_to(app) and path.relative_to(app).parts[0] not in LITERAL_DIRS


def _read_literals(path: Path) -> list[str]:
    text = path.read_text(encoding="utf-8", errors="replace")
    return [lit for args in FS_READ.findall(text) for lit in PARENT_LITERAL.findall(args)]


def _rel(root: Path, path: Path) -> str:
    return path.relative_to(root).as_posix()


def compute_dependencies(root: Path) -> WebDependencies:
    """The app's external build closure and test inputs, from the tree at ``root``."""
    root = root.resolve()
    app = root / WEB_ROOT
    deps = WebDependencies(unresolved=_alias_problems(app))
    external: set[Path] = set()
    pending = list(_sources(app)) + list(_sources(app, CSS_SUFFIXES))
    seen: set[Path] = set()
    while pending:
        source = pending.pop()
        if source in seen:
            continue
        seen.add(source)
        inside = source.is_relative_to(app)
        if source.suffix in SOURCE_SUFFIXES and (not inside or _is_build_source(app, source)):
            text = source.read_text(encoding="utf-8", errors="replace")
            for match in COMPUTED_IMPORT.finditer(text):
                line = text.count("\n", 0, match.start()) + 1
                deps.unresolved.append(f"{_rel(root, source)}:{line}: computed import/require is outside the supported grammar")
            for literal in _read_literals(source):
                target = next((t for t in ((source.parent / literal).resolve(), (app / literal).resolve())
                               if t.exists()), None)
                if target is None:
                    if not (source.parent / literal).resolve().is_relative_to(app):
                        deps.unresolved.append(f"{_rel(root, source)}: filesystem read {literal} does not resolve")
                elif not target.is_relative_to(root):
                    deps.unresolved.append(f"{_rel(root, source)}: filesystem read {literal} (outside the repository)")
                elif not target.is_relative_to(app):
                    external.add(target)
        for spec in _specifiers(source):
            if spec.startswith(("http:", "https:", "data:", "#")):
                continue
            if spec.startswith("@/"):
                if inside:
                    continue
                spec, base = "./" + spec[2:], app
            elif spec.startswith("."):
                base = source.parent
            else:
                continue  # a package, pinned by package-lock.json inside the app
            target = _resolve(base, spec)
            if target is None:
                escapes = not (base / spec).resolve().is_relative_to(app)
                if escapes or not inside:
                    deps.unresolved.append(f"{_rel(root, source)}: {spec}")
                continue
            if not target.is_relative_to(root):
                deps.unresolved.append(f"{_rel(root, source)}: {spec} (outside the repository)")
            elif not target.is_relative_to(app):
                external.add(target)
                if target.suffix in SOURCE_SUFFIXES + CSS_SUFFIXES:
                    pending.append(target)
    deps.build = sorted(_rel(root, p) for p in external)
    literals: set[str] = set()
    for folder in LITERAL_DIRS:
        for source in _sources(app / folder) if (app / folder).is_dir() else ():
            for literal in REPO_LITERAL.findall(source.read_text(encoding="utf-8", errors="replace")):
                literal = literal.rstrip("/")
                if (root / literal).exists() and not _touches(literal, [WEB_ROOT]):
                    literals.add(literal)
    deps.tests = sorted(literals - set(deps.build))
    deps.unresolved.sort()
    return deps


def _touches(path: str, entries: Iterable[str]) -> bool:
    return any(path == e or path.startswith(e + "/") for e in entries)


def committed_manifest(root: Path) -> dict | None:
    try:
        return json.loads((root / MANIFEST).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None


def manifest_is_current(root: Path) -> bool:
    """The committed manifest equals the recomputed closure, with nothing unresolved."""
    deps = compute_dependencies(root)
    return not deps.unresolved and committed_manifest(root) == deps.as_manifest()


def web_impacted(root: Path, files: Sequence[str]) -> bool:
    """Whether P1 must run.

    The manifest decides only when it is current: an unreadable, stale or
    unresolved manifest selects P1, whose ``web-deps`` check then names the
    problem, rather than letting an incomplete manifest skip it.
    """
    manifest = committed_manifest(root)
    if manifest is None or not manifest_is_current(root):
        return True
    entries = [*manifest.get("build", []), *manifest.get("tests", [])]
    return any(p.startswith(WEB_ROOT + "/") or p in WEB_CI_FILES or _touches(p, entries) for p in files)


def write_manifest(root: Path) -> int:
    deps = compute_dependencies(root)
    if deps.unresolved:
        print("web dependencies: unresolved imports; manifest not written", file=sys.stderr)
        for line in deps.unresolved:
            print(f"    {line}", file=sys.stderr)
        return 1
    (root / MANIFEST).write_text(json.dumps(deps.as_manifest(), indent=2) + "\n", encoding="utf-8")
    print(f"wrote {MANIFEST}: {len(deps.build)} build, {len(deps.tests)} test dependencies")
    return 0


def manifest_problems(root: Path) -> list[str]:
    deps = compute_dependencies(root)
    problems = [f"unresolved import {line}" for line in deps.unresolved]
    committed = committed_manifest(root)
    if committed is None:
        problems.append(f"{MANIFEST} missing or not JSON")
    elif committed != deps.as_manifest():
        for key in ("build", "tests"):
            have, want = set(committed.get(key, [])), set(getattr(deps, key))
            problems += [f"{key}: {p} missing from manifest" for p in sorted(want - have)]
            problems += [f"{key}: {p} in manifest but no longer a dependency" for p in sorted(have - want)]
        if not problems:
            problems.append(f"{MANIFEST} header differs from the generator's")
        problems.append(f"regenerate with: {GENERATOR}")
    return problems


def _run(name: str, command: Sequence[str], cwd: Path, env: dict[str, str] | None = None) -> str | None:
    try:
        result = subprocess.run(list(command), cwd=cwd, capture_output=True, text=True,
                                check=False, timeout=WEB_TIMEOUT_SECONDS,
                                env=None if env is None else {**os.environ, **env})
    except subprocess.TimeoutExpired:
        return f"{name}: timed out after {WEB_TIMEOUT_SECONDS}s"
    except OSError as error:
        return f"{name}: {error}"
    if result.returncode == 0:
        return None
    tail = (result.stdout + "\n" + result.stderr).strip().splitlines()[-15:]
    return "\n".join([f"{name}: exit {result.returncode}", *("    " + x for x in tail)])


def hub_rebuild_problems(app: Path) -> list[str]:
    """The hub generator must reproduce every page it writes, byte for byte."""
    with tempfile.TemporaryDirectory(prefix="hub-rebuild-") as scratch:
        out = Path(scratch)
        failure = _run("hub build", [sys.executable, "hub/build.py", "--output", str(out)], app)
        if failure:
            return [failure]
        built = sorted(p for p in out.rglob("*") if p.is_file())
        if not built:
            return ["hub build: wrote no files"]
        problems = []
        for path in built:
            rel = path.relative_to(out).as_posix()
            committed = app / "public" / rel
            if not committed.is_file():
                problems.append(f"hub build: public/{rel} is generated but not committed")
            elif committed.read_bytes() != path.read_bytes():
                problems.append(f"hub build: public/{rel} differs from a fresh build")
        return problems


def product_check_problems(root: Path) -> list[str]:
    app = root / WEB_ROOT
    npx = shutil.which("npx")
    npm = shutil.which("npm")
    if npx is None or npm is None:
        return ["npm/npx not found; P1 needs Node (version in .nvmrc)"]
    if not (app / "node_modules").is_dir():
        return [f"{WEB_ROOT}/node_modules missing; run npm ci there first"]
    steps = (
        ("next typegen", [npx, "next", "typegen"]),
        ("tsc", [npx, "tsc", "--noEmit"]),
        ("lint", [npm, "run", "lint", "--silent"]),
        ("node --test", [npm, "test", "--silent"]),
        ("hub validate", [sys.executable, "hub/validate.py", "public", "hub/content"]),
    )
    problems = [p for p in (_run(name, command, app) for name, command in steps) if p]
    return problems + hub_rebuild_problems(app)


def _wait_ready(url: str, server: subprocess.Popen[str]) -> str | None:
    deadline = time.monotonic() + E2E_START_CEILING_SECONDS
    while time.monotonic() < deadline:
        if server.poll() is not None:
            return f"next start exited with {server.returncode} before serving"
        try:
            opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
            with opener.open(url, timeout=5) as response:
                if response.status == 200:
                    return None
        except (urllib.error.URLError, OSError):
            pass
        time.sleep(1)
    return f"next start did not serve {url} within {E2E_START_CEILING_SECONDS}s"


def release_e2e_problems(root: Path, port: int = E2E_PORT) -> list[str]:
    """Build, serve and drive the app in a browser. Every step must pass."""
    app = root / WEB_ROOT
    npm = shutil.which("npm")
    if npm is None:
        return ["npm not found; the release lane needs Node (version in .nvmrc)"]
    if not (app / "node_modules").is_dir():
        return [f"{WEB_ROOT}/node_modules missing; run npm ci there first"]
    failure = _run("next build", [npm, "run", "build"], app, E2E_ENV)
    if failure:
        return [failure]
    url = f"http://127.0.0.1:{port}"
    with tempfile.TemporaryDirectory(prefix="web-e2e-") as shots:
        server = subprocess.Popen([npm, "start"], cwd=app, text=True, stdout=subprocess.DEVNULL,
                                  stderr=subprocess.DEVNULL, start_new_session=True,
                                  env={**os.environ, **E2E_ENV, "PORT": str(port)})
        try:
            failure = _wait_ready(url + "/", server) or _run(
                "playwright e2e", [npm, "run", "test:e2e"], app, {"BASE_URL": url, "SHOT_DIR": shots})
        finally:
            if server.poll() is None:
                os.killpg(server.pid, 15)
                try:
                    server.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    os.killpg(server.pid, 9)
    return [failure] if failure else []

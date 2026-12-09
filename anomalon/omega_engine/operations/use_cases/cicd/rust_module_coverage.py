#!/usr/bin/env python3
"""rust_module_coverage.py -- .rs files on disk that no `mod` chain reaches.

WHY THIS EXISTS
---------------
Between 2026-03-25 and 2026-08-04 no routinely-executed gate compiled this
workspace. `rust-ci.yml` is dead (Actions is disabled repo-wide) and
`local_ci.py` compiles nothing by operator ruling (2026-07-21). The measured
consequence was ~46 modules / ~16,267 LOC written, committed, and never
compiled -- because a `.rs` file that no `mod` declaration reaches is not a
compile error. It is not anything. Cargo simply never opens it.

That is the specific blindness this script closes, and it closes it WITHOUT
compiling: reachability is a property of the `mod` graph, not of type checking.
Cost is one `cargo metadata --no-deps` plus a file walk, so the 2026-07-21
ruling is untouched -- this is not `cargo check` wearing a hat.

TWO FINDINGS
------------
orphans (BLOCKING, ratcheted)
    A `.rs` file under a package directory that no chain of `mod` declarations
    reaches from any of that package's cargo targets. Ratcheted against
    `rust_module_coverage_baseline.json`: the ~37 known orphans are recorded,
    and only NEWLY introduced ones fail. A flag-day would be ignored; a ratchet
    stops the backlog growing while it is worked down.

stale intra-workspace `use` paths (ADVISORY, never blocks)
    `use some_member::a::b::...` where `a::b` names no module in that member's
    module tree. This is the `omega_solvers::phi1` defect class -- a module
    flattened or renamed, leaving three consumers naming a path that no longer
    exists. It is ADVISORY because resolving Rust paths properly needs name
    resolution: `pub use` re-exports, `#[macro_export]`, and glob re-exports can
    all make a legitimate path look absent. Reporting it as blocking would train
    people to ignore the whole script.

AuthorityEffect: None -- read-only audit. Mints nothing, mutates nothing.

USAGE
    python scripts/rust_module_coverage.py              # audit, ratcheted
    python scripts/rust_module_coverage.py --advisory   # + stale `use` report
    python scripts/rust_module_coverage.py --write-baseline
    python scripts/rust_module_coverage.py --test       # self-check falsifiers

Exit 0 clean, 1 on a new orphan (or a rotted baseline), 2 on usage/environment
error.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
WORKSPACE_MANIFEST = REPO_ROOT / "omega_engine" / "crates_rs" / "Cargo.toml"
BASELINE = (
    REPO_ROOT / "anomalon/omega_engine/operations" / "infrastructure" / "baselines"
    / "rust_module_coverage_baseline.json"
)


# ---------------------------------------------------------------------------
# Source stripping
#
# `mod` inside a comment or a string literal is not a declaration. Matching the
# raw text finds "mod foo;" in a doc-comment example and silently marks an
# orphan reachable -- a false NEGATIVE, which is the direction that matters:
# it would hide exactly what the script exists to find.
# ---------------------------------------------------------------------------
def _blank_preserving(segment: str) -> str:
    return "".join(ch if ch == "\n" else " " for ch in segment)


def _skip_line_comment(src: str, index: int, end: int, out: list[str]) -> int:
    newline = src.find("\n", index)
    stop = end if newline < 0 else newline
    out.append(" " * (stop - index))
    return stop


def _skip_block_comment(src: str, index: int, end: int, out: list[str]) -> int:
    # Rust block comments nest.
    depth, cursor = 1, index + 2
    while cursor < end and depth:
        if src[cursor : cursor + 2] == "/*":
            depth, cursor = depth + 1, cursor + 2
        elif src[cursor : cursor + 2] == "*/":
            depth, cursor = depth - 1, cursor + 2
        else:
            cursor += 1
    out.append(_blank_preserving(src[index:cursor]))
    return cursor


def _skip_raw_string(src: str, index: int, end: int, out: list[str]) -> int:
    matched = re.match(r'r(#*)"', src[index:])
    hashes = matched.group(1)
    close = '"' + hashes
    found = src.find(close, index + matched.end())
    stop = end if found < 0 else found + len(close)
    out.append(_blank_preserving(src[index:stop]))
    return stop


def _skip_quoted_string(src: str, index: int, end: int, out: list[str]) -> int:
    cursor = index + 1
    while cursor < end:
        if src[cursor] == "\\":
            cursor += 2
            continue
        if src[cursor] == '"':
            cursor += 1
            break
        cursor += 1
    out.append(_blank_preserving(src[index:cursor]))
    return cursor


def strip_noise(src: str) -> str:
    """Blank out comments and string literals, preserving offsets and newlines."""
    out: list[str] = []
    index, end = 0, len(src)
    while index < end:
        character = src[index]
        two = src[index : index + 2]
        if two == "//":
            index = _skip_line_comment(src, index, end, out)
        elif two == "/*":
            index = _skip_block_comment(src, index, end, out)
        elif character == "r" and re.match(r'r#*"', src[index:]):
            index = _skip_raw_string(src, index, end, out)
        elif character == '"':
            index = _skip_quoted_string(src, index, end, out)
        else:
            out.append(character)
            index += 1
    return "".join(out)


# `#[path = "..."]` may sit several attributes above the `mod`, and `mod` may
# carry visibility. Inline `mod foo { ... }` declares NO file and must not be
# followed -- hence the trailing `;` is required.
MOD_DECL = re.compile(
    r"(?P<attrs>(?:\#\s*\[[^\]]*\]\s*)*)"
    r"(?:pub\s*(?:\([^)]*\)\s*)?)?"
    r"(?:unsafe\s+)?mod\s+(?P<name>[A-Za-z_][A-Za-z0-9_]*)\s*;",
    re.S,
)
PATH_ATTR = re.compile(r"\#\s*\[\s*path\s*=\s*\"(?P<p>[^\"]+)\"\s*\]")


def parse_mod_decls(src: str) -> list[tuple[str, str | None]]:
    """(module name, #[path] override or None) for each FILE module declared.

    Declarations are matched against the STRIPPED text so a `mod` inside a
    comment or string is not mistaken for one. The `#[path = "..."]` value is
    then read back from the ORIGINAL text at the same offsets, because stripping
    blanks that string literal too -- `strip_noise` is length-preserving
    precisely so this recovery is exact.
    """
    text = strip_noise(src)
    found: list[tuple[str, str | None]] = []
    for m in MOD_DECL.finditer(text):
        raw_attrs = src[m.start("attrs"):m.end("attrs")]
        pa = PATH_ATTR.search(raw_attrs)
        found.append((m.group("name"), pa.group("p") if pa else None))
    return found


def child_dir(f: Path, is_root: bool) -> Path:
    """Directory in which `f`'s submodule files live.

    A crate root (`lib.rs`, `main.rs`, any target `src_path`) and a `mod.rs`
    own their containing directory. Any other module file `dir/name.rs` owns
    `dir/name/`.
    """
    if is_root or f.name == "mod.rs":
        return f.parent
    return f.parent / f.stem


def resolve_children(f: Path, is_root: bool) -> list[Path]:
    try:
        src = f.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return []
    base = child_dir(f, is_root)
    kids: list[Path] = []
    for name, path_attr in parse_mod_decls(src):
        if path_attr:
            cand = (base / path_attr).resolve()
            if cand.is_file():
                kids.append(cand)
            continue
        for cand in (base / f"{name}.rs", base / name / "mod.rs"):
            if cand.is_file():
                kids.append(cand.resolve())
                break
    return kids


def reachable_from(roots: list[Path]) -> set[Path]:
    """Transitive closure of the `mod` graph from a package's cargo targets."""
    seen: set[Path] = set()
    stack = [(r.resolve(), True) for r in roots if r.is_file()]
    while stack:
        f, is_root = stack.pop()
        if f in seen:
            continue
        seen.add(f)
        for k in resolve_children(f, is_root):
            if k not in seen:
                stack.append((k, False))
    return seen


# ---------------------------------------------------------------------------
# Workspace inspection
# ---------------------------------------------------------------------------
CARGO_SRC_DIRS = ("src", "tests", "benches", "examples")


def files_under_package(pdir: Path, roots: list[Path] | None = None) -> set[Path]:
    """Every `.rs` file belonging to the package rooted at `pdir`.

    Only cargo's own source territory is scanned: `src/`, `tests/`, `benches/`,
    `examples/`, plus the directory of any target whose manifest gives an
    explicit `path =` outside them. A package directory holds plenty of `.rs`
    that cargo never compiles by design -- the root package `omega_core` spans
    the whole tree, so `research/published/.../*.rs` paper artifacts would
    otherwise be reported as orphan modules. They are unreachable, but that is
    not a defect, and a gate that cries about it will be ignored.

    A package directory can CONTAIN another package: `omega_ops` lives inside
    `omega_layer_applications/`, and the workspace ROOT package `omega_core` is
    manifested at `omega_engine/Cargo.toml`, so its directory is the ENTIRE tree
    -- crates/, archive_crates/, every layer.

    Any directory holding its own `Cargo.toml` is another package's territory.
    Pruning on that, rather than on the workspace-member list, also excludes
    non-member packages such as the quarantined `archive_crates/*`. Without it
    those are attributed to `omega_core` and reported wholesale -- including
    their own `src/lib.rs`, which is a target root and so can never really be an
    orphan. That impossible entry is what exposed the bug.
    """
    scan: set[Path] = {pdir / d for d in CARGO_SRC_DIRS}
    for r in roots or []:
        scan.add(Path(r).resolve().parent)

    found: set[Path] = set()
    for base in sorted(scan):
        if not base.is_dir():
            continue
        for dp, dn, fn in os.walk(base):
            dpp = Path(dp)
            if "target" in dpp.parts or ".git" in dpp.parts:
                dn[:] = []
                continue
            if dpp != pdir and (dpp / "Cargo.toml").is_file():
                dn[:] = []
                continue
            for f in fn:
                if f.endswith(".rs"):
                    found.add((dpp / f).resolve())
    return found


def cargo_metadata() -> dict:
    cargo = os.environ.get("CARGO", "cargo")
    try:
        out = subprocess.run(
            [cargo, "metadata", "--no-deps", "--format-version", "1",
             "--manifest-path", str(WORKSPACE_MANIFEST)],
            capture_output=True, check=False,
        )
    except FileNotFoundError:
        print("rust_module_coverage: cargo not on PATH; cannot audit.", file=sys.stderr)
        sys.exit(2)
    if out.returncode != 0:
        print(out.stderr.decode("utf-8", "replace")[:4000], file=sys.stderr)
        sys.exit(2)
    return json.loads(out.stdout)


def audit() -> tuple[list[str], dict[str, set[str]]]:
    """Return (orphan repo-relative paths, per-member module path set)."""
    meta = cargo_metadata()
    pkgs = meta["packages"]
    pkg_dirs = {p["name"]: Path(p["manifest_path"]).resolve().parent for p in pkgs}

    orphans: list[str] = []
    mod_paths: dict[str, set[str]] = {}

    for p in pkgs:
        pdir = pkg_dirs[p["name"]]
        roots = [Path(t["src_path"]) for t in p["targets"]]
        reach = reachable_from(roots)

        on_disk = files_under_package(pdir, roots)

        for f in sorted(on_disk - reach):
            try:
                orphans.append(f.relative_to(REPO_ROOT).as_posix())
            except ValueError:
                orphans.append(f.as_posix())

        mod_paths[p["name"]] = top_level_names(p, reach)

    return sorted(set(orphans)), mod_paths


INLINE_MOD = re.compile(
    r"(?:pub\s*(?:\([^)]*\)\s*)?)?mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{")
PUB_USE = re.compile(r"^[ \t]*pub\s+use\s+([^;]+);", re.M)
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def _reachable_module_names(reach: set[Path], libdir: Path) -> set[str]:
    names: set[str] = set()
    for path in reach:
        try:
            relative = path.relative_to(libdir)
        except ValueError:
            continue
        head = relative.parts[0]
        names.add(head[:-3] if head.endswith(".rs") else head)
    return names


def _absorb_pub_use(names: set[str], body: str) -> bool:
    if "*" in body:
        return True
    if "{" in body:
        end = body.rindex("}") if "}" in body else len(body)
        inner = body[body.index("{") + 1 : end]
        for item in inner.split(","):
            identifiers = IDENT.findall(item)
            if identifiers:
                names.add(identifiers[-1])
        return False
    identifiers = IDENT.findall(body)
    if identifiers:
        names.add(identifiers[-1])
    return False


def top_level_names(pkg: dict, reach: set[Path]) -> set[str] | None:
    """Names reachable as `crate_name::<here>` from outside the crate.

    Three sources, because `use member::x` resolves against any of them:

      1. top-level module FILES under the lib target's directory
      2. INLINE `pub mod x { ... }` in the lib root -- declares no file, so the
         reachability walk never sees it (`omega_sweeper::usecases`,
         `omega_layer_applications::ports`)
      3. `pub use` RE-EXPORTS in the lib root, which republish another crate's
         item under this crate's name (`omega_facade::calculate_metrics`)

    Returns None when the lib root carries a GLOB re-export (`pub use x::*`):
    the exported set is then unknowable without name resolution, and guessing
    would manufacture false positives. None means "do not check this crate".
    """
    lib = next((t for t in pkg["targets"] if "lib" in t.get("kind", [])), None)
    if lib is None:
        return None
    root = Path(lib["src_path"]).resolve()
    libdir = root.parent

    names = _reachable_module_names(reach, libdir)
    try:
        src = strip_noise(root.read_text(encoding="utf-8", errors="replace"))
    except OSError:
        return names
    names |= set(INLINE_MOD.findall(src))
    for body in PUB_USE.findall(src):
        if _absorb_pub_use(names, body):
            return None
    return names


USE_STMT = re.compile(r"^[ \t]*(?:pub\s+)?use\s+([A-Za-z_][A-Za-z0-9_]*)((?:::[A-Za-z_][A-Za-z0-9_]*)+)", re.M)


def _prune_walk(directory: Path, child_dirs: list[str]) -> bool:
    if "target" in directory.parts or ".git" in directory.parts or "archive_crates" in directory.parts:
        child_dirs[:] = []
        return True
    return False


def _note_stale_use(findings: list[str], path: Path, members: set[str], mod_paths: dict, match: re.Match[str]) -> None:
    crate = match.group(1)
    if crate not in members:
        return
    segments = [segment for segment in match.group(2).split("::") if segment]
    if not segments:
        return
    head = segments[0]
    # `use member::Type::Variant` and `use member::Trait::CONST` are
    # ordinary Rust: the first segment is an ITEM, not a module. An
    # earlier revision of this check flagged all 81 of them
    # (`omega_types::EvidenceCeiling::...`) and was pure noise.
    # Modules are snake_case by convention and by lint
    # (non_snake_case fires on anything else), so restrict to that
    # shape. This trades recall for signal deliberately: an advisory
    # nobody reads is worth less than one that is usually right.
    if not re.fullmatch(r"[a-z][a-z0-9_]*", head):
        return
    known = mod_paths[crate]
    if known is None:  # glob re-export: exported set unknowable
        return
    if head not in known:
        findings.append(
            f"{path.relative_to(REPO_ROOT).as_posix()}: use {crate}::{head}::..."
            f" -- `{head}` is not a module of `{crate}`"
        )


def _scan_stale_file(path: Path, members: set[str], mod_paths: dict, findings: list[str]) -> None:
    src = strip_noise(path.read_text(encoding="utf-8", errors="replace"))
    for match in USE_STMT.finditer(src):
        _note_stale_use(findings, path, members, mod_paths, match)


def stale_uses(mod_paths: dict[str, set[str]]) -> list[str]:
    """ADVISORY: `use member::a::b` where `a::b` names no module in `member`."""
    findings: list[str] = []
    members = set(mod_paths)
    for directory, child_dirs, filenames in os.walk(REPO_ROOT / "omega_engine"):
        current = Path(directory)
        if _prune_walk(current, child_dirs):
            continue
        for filename in filenames:
            if not filename.endswith(".rs"):
                continue
            _scan_stale_file(current / filename, members, mod_paths, findings)
    return sorted(set(findings))


# ---------------------------------------------------------------------------
# Self-check
# ---------------------------------------------------------------------------
def selftest() -> int:
    """Falsifiers for the parser and the reachability walk. No cargo needed."""
    fails: list[str] = []

    def check(name: str, got, want):
        if got != want:
            fails.append(f"  [XXX] {name}: got {got!r}, want {want!r}")
        else:
            print(f"  [ok ] {name}")

    # 1. inline `mod x { }` declares no file
    check("inline mod ignored", parse_mod_decls("mod a { fn f() {} }"), [])
    # 2. plain + pub + visibility-scoped file modules
    check("file mods found",
          parse_mod_decls("mod a;\npub mod b;\npub(crate) mod c;"),
          [("a", None), ("b", None), ("c", None)])
    # 3. #[path] override captured
    check("path attr", parse_mod_decls('#[path = "x/y.rs"]\nmod z;'), [("z", "x/y.rs")])
    # 4. #[cfg] mod is still a file module
    check("cfg mod kept", parse_mod_decls("#[cfg(test)]\nmod t;"), [("t", None)])
    # 5. `mod` in a line comment is NOT a declaration
    check("comment ignored", parse_mod_decls("// mod ghost;\nmod real;"), [("real", None)])
    # 6. `mod` in a string literal is NOT a declaration
    check("string ignored", parse_mod_decls('let s = "mod ghost;";\nmod real;'),
          [("real", None)])
    # 7. nested block comment
    check("nested block comment",
          parse_mod_decls("/* outer /* inner mod ghost; */ still */ mod real;"),
          [("real", None)])

    # 8-10. Reachability on a real temp tree, including the two falsifiers the
    # plan requires: an introduced orphan must be CAUGHT, and a reachable file
    # must NOT be reported.
    tmp = Path(tempfile.mkdtemp(prefix="rmc_"))
    try:
        src = tmp / "src"
        (src / "deep").mkdir(parents=True)
        (src / "lib.rs").write_text("mod a;\n#[path = \"deep/odd.rs\"]\nmod odd;\n", encoding="utf-8")
        (src / "a.rs").write_text("mod b;\n", encoding="utf-8")
        (src / "a").mkdir()
        (src / "a" / "b.rs").write_text("// leaf\n", encoding="utf-8")
        (src / "deep" / "odd.rs").write_text("// via #[path]\n", encoding="utf-8")
        (src / "orphan.rs").write_text("// nobody declares me\n", encoding="utf-8")

        reach = reachable_from([src / "lib.rs"])
        names = {p.name for p in reach}
        check("walks nested mod chain", names, {"lib.rs", "a.rs", "b.rs", "odd.rs"})
        check("orphan NOT reachable", (src / "orphan.rs").resolve() in reach, False)
        check("#[path] target reachable", (src / "deep" / "odd.rs").resolve() in reach, True)

        # 11. FALSIFIER: break the chain -> a previously reachable file becomes
        # an orphan. If this does not change the answer, the walk is not reading
        # `mod` declarations at all and every result above is vacuous.
        (src / "a.rs").write_text("// mod b;  <- now commented out\n", encoding="utf-8")
        reach2 = reachable_from([src / "lib.rs"])
        check("breaking the chain orphans the leaf",
              (src / "a" / "b.rs").resolve() in reach2, False)

        # 12-13. Nested-package pruning. A sub-directory with its own Cargo.toml
        # belongs to another package; attributing its files to the parent is how
        # the first audit reported 531 orphans including impossible `src/lib.rs`
        # entries for the quarantined archive_crates.
        # The nested package is placed INSIDE src/ deliberately: anywhere else it
        # would be excluded merely by not being a cargo source dir, and the
        # Cargo.toml pruning would go untested.
        sub = src / "nested"
        (sub / "src").mkdir(parents=True)
        (sub / "Cargo.toml").write_text("[package]\nname='sub'\n", encoding="utf-8")
        (sub / "src" / "lib.rs").write_text("// other package\n", encoding="utf-8")
        (tmp / "Cargo.toml").write_text("[package]\nname='outer'\n", encoding="utf-8")
        owned = files_under_package(tmp)
        check("nested package excluded",
              (sub / "src" / "lib.rs").resolve() in owned, False)
        check("own files still collected",
              (src / "lib.rs").resolve() in owned, True)

        # 14. Non-cargo territory is not scanned at all. `omega_core`'s package
        # dir is the whole tree, so research artifacts with a .rs extension would
        # otherwise be reported as orphan modules.
        (tmp / "research").mkdir()
        (tmp / "research" / "paper_snippet.rs").write_text("fn demo() {}\n", encoding="utf-8")
        check("non-source dir ignored",
              (tmp / "research" / "paper_snippet.rs").resolve() in files_under_package(tmp),
              False)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

    print()
    if fails:
        print("\n".join(fails))
        print(f"selftest: FAILED ({len(fails)} falsifier(s) did not hold)")
        return 1
    print("selftest: PASS (14 falsifiers)")
    return 0


def _write_orphan_baseline(orphans: list[str]) -> int:
    BASELINE.write_text(
        json.dumps({
            "_comment": (
                "Accepted orphan backlog for scripts/rust_module_coverage.py. "
                "A `.rs` file listed here is on disk but reachable from no `mod` "
                "chain, so cargo never compiles it. This is a RATCHET: entries "
                "may be REMOVED (by declaring or deleting the module) but adding "
                "one requires a deliberate edit. Shrink it; do not grow it."
            ),
            "orphans": orphans,
        }, indent=2) + "\n",
        encoding="utf-8",
    )
    print(f"baseline written: {len(orphans)} orphan(s) -> {BASELINE.name}")
    return 0


def _accepted_orphans() -> list[str]:
    if not BASELINE.is_file():
        return []
    return json.loads(BASELINE.read_text(encoding="utf-8")).get("orphans", [])


def _print_healed(healed: list[str]) -> None:
    if not healed:
        return
    print(f"  baseline entries now resolved                 : {len(healed)}")
    for entry in healed[:20]:
        print(f"      {entry}")
    print("  -> run --write-baseline to shrink the ratchet.")


def _print_advisory(mod_paths: dict) -> None:
    stale = stale_uses(mod_paths)
    skipped = sorted(key for key, value in mod_paths.items() if value is None)
    print(f"\nADVISORY -- intra-workspace `use` naming a non-module: {len(stale)}")
    for entry in stale[:40]:
        print(f"      {entry}")
    # Say what was NOT checked. A crate whose lib root carries a glob
    # re-export has an unknowable export set, so it is skipped entirely --
    # reporting only the findings would read as full coverage.
    print(
        f"  coverage: {len(mod_paths) - len(skipped)}/{len(mod_paths)} members checked; "
        f"{len(skipped)} skipped (glob re-export or no lib target)"
    )
    if skipped:
        print(f"    skipped: {', '.join(skipped)}")
    print("  (advisory only: `pub use` re-exports can make a valid path look absent)")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--test", action="store_true", help="run self-check falsifiers")
    ap.add_argument("--advisory", action="store_true", help="also report stale `use` paths")
    ap.add_argument("--write-baseline", action="store_true",
                    help="record current orphans as the accepted backlog")
    args = ap.parse_args()
    if args.test:
        return selftest()
    orphans, mod_paths = audit()
    if args.write_baseline:
        return _write_orphan_baseline(orphans)
    accepted = _accepted_orphans()
    new = [orphan for orphan in orphans if orphan not in accepted]
    healed = [entry for entry in accepted if entry not in orphans]
    print(f"orphan modules (on disk, no `mod` reaches them) : {len(orphans)}")
    print(f"  accepted by baseline                          : {len(orphans) - len(new)}")
    print(f"  NEW (blocking)                                : {len(new)}")
    for orphan in new:
        print(f"      {orphan}")
    _print_healed(healed)
    if args.advisory:
        _print_advisory(mod_paths)
    if new:
        print("\nrust_module_coverage: FAILED -- a new module is reachable from no `mod` "
              "chain, so cargo will never compile it. Declare it, or delete it.")
        return 1
    print("\nrust_module_coverage: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())

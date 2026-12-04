"""Resolve a recorded source by collection, relative path, revision and content."""
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tempfile

class ComputationRoot(type(Path())):
    """Send logical derivation names to the dag directory."""

    def __truediv__(self, other):
        return self.joinpath(other)

    def joinpath(self, *parts):
        relative = Path(*parts)
        text = str(relative).replace("\\", "/")
        if text.startswith("./"):
            text = text[2:]
        if text == "computation_dag.json" or text == "derivations" or text.startswith("derivations/"):
            return Path(self, "dag", relative)
        if relative.parts[:2] == ("lean", "external"):
            return Path(self, "lean4", "External" + relative.name)
        if relative.parts[:2] == ("lean", "ComputationReview"):
            return Path(self, "lean4", *relative.parts[2:])
        if relative.parts[:1] == ("rust",):
            return Path(self, "code", *relative.parts[1:])
        return Path(self, relative)


ROOT = ComputationRoot(Path(__file__).resolve().parents[1])
PACKAGE = "experiments/computation/from_u0_to_computation/lean4/"
EVIDENCE_REVISION = "85c26cfd3ecf00ef4f7060325b6a7b44210aa797"


def require(condition, message):
    if not condition:
        raise ValueError(str(message))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def tagged_digest(data):
    return "sha256:" + digest(data)


def relative(name):
    p = PurePosixPath(name)
    require(p.parts and not p.is_absolute() and ".." not in p.parts
            and ":" not in name and "\\" not in name, f"invalid source path {name!r}")
    return p


def cache_dir():
    return Path(os.environ.get("COMPUTATION_CACHE", Path(tempfile.gettempdir()) / "omega-computation")).resolve()


def repositories():
    # Unpublished corpus inputs may be supplied separately from this checkout.
    project = Path(os.environ.get("COMPUTATION_SOURCE_ROOT", ROOT.parents[1])).resolve()
    return {"omega_codex": project,
            "formal-math": Path(os.environ.get("COMPUTATION_FORMAL_MATH", project.parent / "formal-math")).resolve(),
            "openai-math": Path(os.environ.get("COMPUTATION_OPENAI_MATH", project.parent / "math")).resolve()}


def revision_bytes(graph, revision, path):
    require(re.fullmatch(r"[0-9a-f]{40}", revision), "invalid revision")
    return subprocess.check_output(["git", "-C", graph["source_root"], "cat-file", "blob",
                                    revision + ":" + str(relative(path))])


def guide_bytes(graph, path):
    return revision_bytes(graph, graph["guide"]["repository_revision"], path)


def valid(path, row):
    return path.is_file() and path.stat().st_size == row["size_bytes"] and digest(path.read_bytes()) == row["sha256"]


def install(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        staged = Path(tmp.name)
        try:
            tmp.write(data)
        except BaseException:
            tmp.close()
            staged.unlink(missing_ok=True)
            raise
    try:
        os.replace(staged, path)
    finally:
        staged.unlink(missing_ok=True)


_objects = {}


def bind_paths(repo, revision, paths):
    """Ask Git for only the referenced tree paths, in a single ordered batch."""
    require(re.fullmatch(r"[0-9a-f]{40}", revision), "invalid revision")
    known = _objects.setdefault((repo, revision), {})
    missing = sorted(set(paths) - known.keys())
    if missing:
        for name in missing:
            relative(name)
            require("\n" not in name and "\r" not in name, "invalid Git path")
        request = "".join(f"{revision}:{name}\n" for name in missing).encode()
        lines = subprocess.check_output(["git", "-C", str(repo), "cat-file",
                                         "--batch-check=%(objecttype) %(objectname)"], input=request).splitlines()
        for name, line in zip(missing, lines, strict=True):
            kind, _, oid = line.partition(b" ")
            known[name] = oid.decode() if kind == b"blob" else None
    return known


def blob_at(repo, revision, path):
    return bind_paths(repo, revision, [path])[path]


# These public commits contain the original z_jhc intake paths. Each fallback
# must match the recorded Git blob before any bytes can be restored.
INTAKE_REPLAY_COMMITS = {
    "5add6bb4b7d4dc2872e14464e8fa3b6159fc0d6a": "ccdba1245885bbf97ef62c53ee836cb9117d2472",
    "bf95a156dba2ba3562804493cdadbfbf789a7317": "32e16bdf8d0dc67c46508057cf59d5d110b4aec1",
}


def intake_snapshot(repo, snap):
    alternate = INTAKE_REPLAY_COMMITS.get(snap["revision"])
    path = snap["path"]
    if (alternate and snap["repository"] == "omega_codex" and path.startswith(Z_JHC_RECORDED)
            and blob_at(repo, snap["revision"], path) is None
            and blob_at(repo, alternate, path) == snap["blob"]):
        return dict(snap, revision=alternate)
    return snap


def restore_group(repo, entries):
    with subprocess.Popen(["git", "-C", str(repo), "cat-file", "--batch"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        try:
            for row, snap, dest in entries:
                oid = snap["blob"]
                require(blob_at(repo, snap["revision"], snap["path"]) == oid, row["id"])
                proc.stdin.write((oid + "\n").encode("ascii"))
                proc.stdin.flush()
                header = proc.stdout.readline().split()
                require(len(header) == 3 and header[:2] == [oid.encode(), b"blob"], oid)
                data = proc.stdout.read(int(header[2]))
                require(proc.stdout.read(1) == b"\n" and len(data) == row["size_bytes"]
                        and digest(data) == row["sha256"], row["id"])
                install(dest, data)
        finally:
            proc.stdin.close()
        require(proc.wait() == 0, "git cat-file")


# Inventory rows keep their recorded path. These working-tree copies moved under code/.
# A recorded experiments/z_jhc/ path also resolves under docs when the bytes match.
# valid() still requires the recorded size and sha256, so an edited copy is not accepted.
Z_JHC_RECORDED = "experiments/z_jhc/"
DOCS = "experiments/computation/docs/"
PAPERS = "experiments/computation/papers/"
LEAN4 = "experiments/computation/lean4/"
MOVED_ZJHC_DOCS = (
    "u0_to_a_bit.md",
    "chatgpt_vs_jeremy_what_is_a_computation.md",
    "classical_computation_definitions.md",
    "deepseek.md",
    "fugu.md",
    "gemini_carbon_high.md",
)
EXACT_ALIASES = {
    **{Z_JHC_RECORDED + name: PAPERS + name for name in MOVED_ZJHC_DOCS},
    **{"experiments/computation/intake/z_jhc/" + name: PAPERS + name for name in MOVED_ZJHC_DOCS},
    "experiments/computation/from_u0_to_computation/sources/computation_proofs.md": PAPERS + "computation_proofs_frozen.md",
    "experiments/computation/from_u0_to_computation/sources/from_first_mark_to_quantum_computing.md": PAPERS + "from_first_mark_to_quantum_computing_frozen.md",
    "experiments/computation/from_u0_to_computation/sources/p_vs_np_and_eth_from_genesis.md": PAPERS + "p_vs_np_and_eth_from_genesis_frozen.md",
    "experiments/computation/from_u0_to_computation/sources/pequalnp_and_external_lean_2026_11_24_receipt.md": PAPERS + "pequalnp_and_external_lean_2026_11_24_receipt.md",
    "experiments/computation/from_u0_to_computation/sources/perplexity_p_np_2026_11_23_receipt.md": PAPERS + "perplexity_p_np_2026_11_23_receipt.md",
    "experiments/computation/from_u0_to_computation/sources/u0_to_a_bit.md": PAPERS + "u0_to_a_bit.md",
    "experiments/computation/computation_proofs.md": PAPERS + "computation_proofs.md",
    "experiments/computation/from_first_mark_to_quantum_computing.md": PAPERS + "from_first_mark_to_quantum_computing.md",
    "experiments/computation/p_vs_np_and_eth_from_genesis.md": PAPERS + "p_vs_np_and_eth_from_genesis.md",
    "experiments/computation/witnessed_difference_erasure/sources/WitnessedDifferenceErasure_seed.lean": LEAN4 + "WitnessedDifferenceErasure_seed.lean",
    "experiments/computation/witnessed_difference_erasure/sources/fano_retraction_gambit/FanoRetractionProbe.lean": LEAN4 + "FanoRetractionProbe.lean",
    "experiments/computation/witnessed_difference_erasure/sources/review_526_witnesses/Review526.lean": LEAN4 + "Review526.lean",
}
RECORDED_DOC_ROOTS = {
    "atlas/archive/080_projection_obstruction/": "atlas/archive/003_projection_obstruction/",
    Z_JHC_RECORDED: DOCS,
    "experiments/computation/intake/z_jhc/": DOCS,
    "experiments/computation/from_u0_to_computation/sources/": DOCS,
    "experiments/computation/from_u0_to_computation/evidence/": DOCS + "evidence/",
    "experiments/computation/from_u0_to_computation/packets/": DOCS + "packets/",
}


def intake_alias(recorded):
    if isinstance(recorded, str):
        exact = EXACT_ALIASES.get(recorded)
        if exact is not None:
            return exact
        for old, current in RECORDED_DOC_ROOTS.items():
            if recorded.startswith(old):
                return current + recorded[len(old):]
    return None


PYTHON_MOVED = {
    "experiments/computation/from_u0_to_computation/code/ca_shortcut_and_hierarchy.py": "experiments/computation/code/ca_shortcut_and_hierarchy.py",
    "experiments/computation/from_u0_to_computation/code/dag_computation_census.py": "experiments/computation/code/dag_computation_census.py",
    "experiments/computation/from_u0_to_computation/code/exact_qi_circuit_replay.py": "experiments/computation/code/exact_qi_circuit_replay.py",
    "experiments/computation/from_u0_to_computation/code/multiway_causal_check.py": "experiments/computation/code/multiway_causal_check.py",
    "experiments/computation/from_u0_to_computation/code/prefix_complexity_census.py": "experiments/computation/code/prefix_complexity_census.py",
    "experiments/computation/from_u0_to_computation/code/test_computation_road.py": "experiments/computation/code/tests/test_computation_road.py",
    "experiments/computation/from_u0_to_computation/code/tests/__init__.py": "experiments/computation/code/tests/__init__.py",
    "experiments/computation/from_u0_to_computation/code/tests/test_computation_road_suite.py": "experiments/computation/code/tests/test_computation_road_suite.py",
    "experiments/computation/from_u0_to_computation/code/toffoli_and_ski_check.py": "experiments/computation/code/toffoli_and_ski_check.py",
    "experiments/computation/sources/snapshot_recovery/tier1_lean_spec_spotcheck.py": "experiments/computation/code/tier1_lean_spec_spotcheck_snapshot.py",
    "experiments/computation/witnessed_difference_erasure/code/erasure_census.py": "experiments/computation/code/erasure_census.py",
    "experiments/computation/witnessed_difference_erasure/code/review_bridges_check.py": "experiments/computation/code/review_bridges_check.py",
    "experiments/computation/witnessed_difference_erasure/sources/fano_retraction_gambit/check_gambit.py": "experiments/computation/code/check_gambit.py",
    "experiments/computation/witnessed_difference_erasure/sources/review_526_witnesses/check_526.py": "experiments/computation/code/check_526.py",
    "experiments/z_jhc/pfp_classical_computation/check_packet.py": "experiments/computation/code/check_packet.py",
    "experiments/z_jhc/pfp_classical_computation/pfp_cc/__init__.py": "experiments/computation/code/pfp_cc/__init__.py",
    "experiments/z_jhc/pfp_classical_computation/pfp_cc/canonical.py": "experiments/computation/code/pfp_cc/canonical.py",
    "experiments/z_jhc/pfp_classical_computation/pfp_cc/immune.py": "experiments/computation/code/pfp_cc/immune.py",
    "experiments/z_jhc/pfp_classical_computation/pfp_cc/operad_runner.py": "experiments/computation/code/pfp_cc/operad_runner.py",
    "experiments/z_jhc/pfp_classical_computation/pfp_cc/oracles.py": "experiments/computation/code/pfp_cc/oracles.py",
    "experiments/z_jhc/pfp_classical_computation/pfp_cc/prompt_family.py": "experiments/computation/code/pfp_cc/prompt_family.py",
    "experiments/z_jhc/pfp_classical_computation/pfp_cc/providers.py": "experiments/computation/code/pfp_cc/providers.py",
    "experiments/z_jhc/pfp_classical_computation/pfp_cc/transition_verifier.py": "experiments/computation/code/pfp_cc/transition_verifier.py",
    "experiments/z_jhc/pfp_classical_computation/pfp_cc/workflow.py": "experiments/computation/code/pfp_cc/workflow.py",
    "experiments/z_jhc/pfp_classical_computation/run_campaign.py": "experiments/computation/code/run_campaign.py",
    "experiments/z_jhc/pfp_classical_computation/tests/test_pfp_classical_computation.py": "experiments/computation/code/tests/test_pfp_classical_computation.py",
    "experiments/z_jhc/pfp_classical_computation/tests/test_pr587_review_regressions.py": "experiments/computation/code/tests/test_pr587_review_regressions.py",
}


def resolve_sources(rows, root=ROOT):
    repos = repositories()
    cache = cache_dir() / "sources"
    reconstructed = 0
    groups = defaultdict(set)
    for row in rows:
        snap = row.get("git_snapshot") or row.get("recovery_git")
        if snap:
            groups[(repos[snap["repository"]], snap["revision"])].add(snap["path"])
    for (repo, revision), paths in groups.items():
        bind_paths(repo, revision, paths)
    pending = defaultdict(list)
    for row in rows:
        snap = row.get("git_snapshot") or row.get("recovery_git")
        owner = row.get("source_repository", snap["repository"] if snap else "omega_codex")
        repo = repos[owner]
        rel = relative(row.get("source_path", snap["path"] if snap else row["path"]))
        logical = relative(row["path"])
        dest = cache / row["sha256"] / logical
        require(re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) and dest.resolve().is_relative_to(cache), logical)
        if snap:
            snap = intake_snapshot(repos[snap["repository"]], snap)
            require(re.fullmatch(r"[0-9a-f]{40}", snap["blob"]) and
                    blob_at(repos[snap["repository"]], snap["revision"], snap["path"]) == snap["blob"],
                    f"unbound revision, path or blob for {row['id']}")
        moved = PYTHON_MOVED.get(rel.as_posix())
        aliased = intake_alias(rel.as_posix()) if owner == "omega_codex" else None
        candidates = ([repo / relative(moved)] if moved else [])
        if aliased:
            current = relative(aliased)
            candidates.extend((root.parents[1] / current, repo / current))
        if owner == "omega_codex":
            candidates.append(root.parents[1] / rel)
        candidates.extend((repo / rel, dest))
        found = next((p for p in dict.fromkeys(candidates) if valid(p, row)), None)
        if found is None and owner == "openai-math" and (repo / rel).is_file():
            public = (repo / rel).read_bytes().replace(b"\r\n", b"\n")
            captured = public.replace(b"\n", b"\r\n")
            if digest(captured) == row["sha256"] and len(captured) == row["size_bytes"]:
                install(dest, captured)
                reconstructed += 1
                found = dest
        if found is None:
            require(snap, f"missing exact {owner} input {rel} ({row['sha256']})")
            pending[repos[snap["repository"]]].append((row, snap, dest))
            found = dest
        row["location"] = str(found)
        if "git_snapshot" in row:
            row["git_snapshot"] = dict(snap, repository=str(repos[snap["repository"]]))
    for repo, entries in pending.items():
        restore_group(repo, entries)
    return reconstructed + sum(map(len, pending.values()))


def load_context(root=ROOT):
    root = ComputationRoot(root)
    graph = json.loads((root / "computation_dag.json").read_bytes())
    graph["source_root"] = str(repositories()["omega_codex"])
    rows = [json.loads(line) for line in (root / graph["source_inventory"]).read_bytes().splitlines()]
    resolve_sources(rows, root)
    return graph, rows


def source_bytes(row):
    raw = Path(row["location"]).read_bytes()
    require(digest(raw) == row["sha256"], row["path"])
    return raw

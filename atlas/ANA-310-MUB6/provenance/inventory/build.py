"""Index the working Rust sources and pinned MUB corpus and DAG using the standard library."""

import argparse
import collections
import csv
import hashlib
import json
import re
import subprocess
import zipfile
from functools import lru_cache
from io import StringIO
from pathlib import Path
from urllib.parse import unquote

try:
    import tomllib
except ModuleNotFoundError:  # Python 3.8–3.10
    import tomli as tomllib

ROOT = Path(__file__).resolve().parents[5]
PROJECT = Path("atlas/papers/006_quantum_mechanics_and_gravity/006_mub")
LEGACY_PROJECT = Path("experiments/noah_invariant_systems_mub")
PROGRAMS = ("0_mub_invariant_systems", "1_mub_omega_extension", "2_mub_invariant_systems_20261201", "mub6")
PIN = "c5735d7fd1d9e916c67e27203b0d4b987fafcd92"
PACKAGE = "code/rust/math/mub/"
TOPIC = re.compile(r"mub|mutually[ _-]*unbiased|unbiased (?:bases|basis|vectors?)|"
                   r"di[tţț]a[ _-]*(?:torus|seed)|sz[oöő]ll?[oöő]si|haagerup|matolcsi|"
                   r"tao.{0,12}(?:matrix|laurent)|two[ _-]*circulant|frame[ _-]*potential|"
                   r"zauner.{0,12}conjecture|hadamard.{0,16}(?:order.?six|cube.?fiber)", re.I)
RUST_NAME = re.compile(r"[A-Za-z0-9_-]+\.rs\b")
GRAPH_ID = re.compile(r"\b(?:DER|OWE|IMG|TFQ)-[0-9]+\b")
LINK = re.compile(r"\]\(([^\s)]+)\)|^\[[\w-]+\]:\s+(\S+)", re.M)


def git(*args, data=None):
    return subprocess.check_output(["git", *args], cwd=ROOT, input=data)


def tsv(header, rows):
    stream = StringIO(newline="")
    writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
    writer.writerow(header)
    writer.writerows(rows)
    return stream.getvalue()


def save(directory, name, contents):
    directory.mkdir(parents=True, exist_ok=True)
    (directory / name).write_bytes(contents.encode())


@lru_cache(maxsize=1)
def disposition_paths():
    ledger = ROOT / PROJECT / "documentation/monograph_disposition.jsonl"
    return {row["path"]: row["current_path"] for row in map(json.loads, ledger.read_bytes().splitlines())}


def relocate_project_path(path):
    legacy_prefix = LEGACY_PROJECT.as_posix() + "/"
    if path.startswith(legacy_prefix):
        path = PROJECT.as_posix() + "/" + path[len(legacy_prefix):]
    original = (PROJECT / PROGRAMS[0]).as_posix() + "/"
    if path.startswith(original):
        path = (PROJECT / PROGRAMS[1]).as_posix() + "/" + path[len(original):]
    return disposition_paths().get(path, path)


def git_tree(revision, *paths):
    entries = {}
    for row in git("ls-tree", "-rz", revision, "--", *paths).decode().rstrip("\0").split("\0"):
        if not row:
            continue
        meta, path = row.split("\t", 1)
        entries[path] = meta.split()[2]
    return entries


def stream_digest(stream):
    digest = hashlib.sha256()
    for chunk in iter(lambda: stream.read(1 << 20), b""):
        digest.update(chunk)
    return digest.hexdigest()


def lfs_source(path, oid, size, extra):
    store = Path(git("rev-parse", "--git-common-dir").decode().strip())
    locations = [
        ROOT / path,
        ROOT / relocate_project_path(path),
        ROOT / store / "lfs/objects" / oid[:2] / oid[2:4] / oid,
        *extra,
    ]
    for candidate in locations:
        if candidate.is_file() and candidate.stat().st_size == size:
            with candidate.open("rb") as stream:
                if stream_digest(stream) == oid:
                    return candidate
    raise ValueError(f"Missing LFS payload {path} ({oid}). Hydrate it or supply --lfs-object PATH.")


def source_register(revision, archive_zip, lfs_objects):
    project_in_rev = PROJECT
    paths = git_tree(revision, *((project_in_rev / p).as_posix() for p in PROGRAMS))
    if not paths:
        project_in_rev = LEGACY_PROJECT
        paths = git_tree(revision, *((project_in_rev / p).as_posix() for p in PROGRAMS))
    prefixes = (PROJECT.as_posix() + "/", LEGACY_PROJECT.as_posix() + "/")
    def revision_path(path):
        for prefix in prefixes:
            if path.startswith(prefix):
                return (project_in_rev / path[len(prefix):]).as_posix()
        return path
    refs = collections.defaultdict(set)
    for doc in ("paper.md", "paper_claim_ledger.md", "paper_change_log.md", "system_inventory.md"):
        source = ROOT / PROJECT / doc
        if not source.exists():
            continue
        for match in LINK.finditer(source.read_text(encoding="utf-8")):
            link = unquote(next(group for group in match.groups() if group)).split("#")[0]
            match_path = re.search(r"github\.com/dbccpage/omega_codex/(?:blob|tree)/[^/]+/(.+)", link)
            if match_path:
                path = match_path[1]
            elif link and "://" not in link:
                path = (source.parent / link).resolve().relative_to(ROOT).as_posix()
            else:
                continue
            path = revision_path(path)
            if path in paths:
                refs[path].add(doc)
    kit = project_in_rev / PROGRAMS[2] / "One_equator_three_axes_verification"
    manifest_path = (kit / "manifest.json").as_posix()
    manifest_bytes = git("cat-file", "blob", paths[manifest_path])
    integrity_path = "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscripts/one-equator-three-axes/evidence/integrity.json"
    integrity = json.loads((ROOT / integrity_path).read_bytes())
    assert hashlib.sha256(manifest_bytes).hexdigest() == integrity["manifest_sha256"]
    kit_inputs = {(kit / p).as_posix(): v for p, v in json.loads(manifest_bytes)["files"].items()}
    assert len(kit_inputs) == integrity["payload_files_verified"]
    used = collections.defaultdict(set)
    used[manifest_path].add(integrity_path)
    for path in kit_inputs:
        used[path].add(manifest_path)
    # These Rust sources include particular archive members by their literal repository paths.
    literal_path = re.compile("(?:" + "|".join(re.escape(p) for p in sorted(prefixes)) + r')[^"\s)]+')
    for path in working_rust():
        if path.startswith(PACKAGE):
            for match in literal_path.finditer((ROOT / path).read_text(encoding="utf-8", errors="replace")):
                target = revision_path(match[0])
                if target in paths:
                    used[target].add(path)
    copies = collections.Counter(paths.values())
    rows = []
    archive = ROOT / PROJECT / "archive"
    blobs = {}
    hydrated = {}
    for path, blob in paths.items():
        if blob not in blobs:
            blobs[blob] = git("cat-file", "blob", blob)
        payload = blobs[blob]
        digest, size = hashlib.sha256(payload).hexdigest(), len(payload)
        pointer = re.fullmatch(rb"version https://git-lfs.github.com/spec/v1\noid sha256:([a-f0-9]{64})\nsize (\d+)\n?", payload)
        if pointer:
            digest, size = pointer[1].decode(), int(pointer[2])
            if archive_zip:
                hydrated[blob] = lfs_source(path, digest, size, lfs_objects)
        if path in kit_inputs:
            assert (digest, size) == (kit_inputs[path]["sha256"], kit_inputs[path]["bytes"]), path
        program = Path(path).relative_to(project_in_rev).parts[0]
        disposition = "linked file" if refs[path] else "evidence input" if used[path] else "archive"
        rows.append((program, path, blob, "git-lfs" if pointer else "git", digest, size, copies[blob],
                     disposition, "|".join(sorted(refs[path])) or "-", "|".join(sorted(used[path])) or "-"))
    manifest = tsv(("program", "repository_path", "git_blob", "storage", "sha256", "bytes",
                    "paths_with_same_blob", "disposition", "direct_file_links_in", "input_of"), rows)
    if revision == PIN:
        # Historical classifications and direct citations describe the original
        # publication. Moving live callers does not revise that edition.
        manifest = (archive / "source_manifest.tsv").read_text(encoding="utf-8")
    else:
        (archive / f"source_manifest_{revision}.tsv").write_text(manifest, encoding="utf-8")
    if archive_zip:
        archive_zip.parent.mkdir(parents=True, exist_ok=True)
        with zipfile.ZipFile(archive_zip, "w", zipfile.ZIP_DEFLATED, compresslevel=6) as bundle:
            bundle.writestr("SOURCE_REVISION.txt", revision + "\n")
            bundle.writestr("source_manifest.tsv", manifest)
            bundle.writestr("README.md", (archive / "README.md").read_bytes())
            for path, blob in paths.items():
                if blob in hydrated:
                    bundle.write(hydrated[blob], path, compress_type=zipfile.ZIP_STORED)
                else:
                    bundle.writestr(path, blobs[blob])
        with zipfile.ZipFile(archive_zip) as bundle:
            for _, path, _, _, digest, size, *_ in rows:
                assert bundle.getinfo(path).file_size == size
                with bundle.open(path) as stream:
                    assert stream_digest(stream) == digest, path
    return len(rows), len(blobs)


def working_rust():
    paths = git("ls-files", "-z", "-co", "--exclude-standard", "--", "code/rust").decode().split("\0")
    return sorted({p for p in paths if p.endswith(".rs") and (ROOT / p).is_file()})


def artifact_paths(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, (list, dict)):
        for item in value.values() if isinstance(value, dict) else value:
            yield from artifact_paths(item)


def rust_and_dag(revision):
    pinned = git_tree(revision, "code/rust", "dag")
    rust = working_rust()
    selected = {}
    for path in rust:
        source = (ROOT / path).read_bytes()
        lines = source.decode("utf-8", errors="replace").splitlines()
        hit = next(((i, m[0]) for i, line in enumerate(lines, 1) if (m := TOPIC.search(line))), None)
        if path.startswith(PACKAGE) or "/representations/mub/" in path or "/tests/mub/" in path:
            reason = "dedicated code or tests"
        elif TOPIC.search(path):
            reason = "named module"
        elif hit:
            reason = "source text"
        elif Path(path).name == "cyclotomic.rs" and "/math/number_theory/" in path:
            reason = "shared arithmetic dependency"
        elif any("hadamard" in line.lower() for line in lines):
            reason = "Hadamard lead; inspect use"
        else:
            continue
        selected[path] = [reason, hit[0] if hit else "-", hit[1] if hit else "-",
                          hashlib.sha256(source).hexdigest()]
    graph = json.loads(git("show", revision + ":dag/derivation_dag.json"))
    direct = collections.defaultdict(set)
    subjects = []
    doc_paths = set()
    for n in graph["nodes"]:
        artifacts = n.get("artifacts", {})
        fields = set()
        for key, value in artifacts.items():
            for path in artifact_paths(value):
                if path in selected:
                    direct[path].add((n["id"], key))
                    fields.add(path)
        docs = [p for p in artifacts.get("doc_refs", []) if isinstance(p, str) and p in pinned]
        title = " ".join(str(n.get(k, "")) for k in ("code", "title", "statement"))
        topic_docs = [p for p in docs if TOPIC.search(p) or "/25_mub/" in p]
        if fields or TOPIC.search(title) or topic_docs:
            subjects.append((n["id"], n["bucket"], n["status_detail"], n["title"],
                             ",".join(n.get("holds_on", [])) or "-", "|".join(sorted(fields)) or "-",
                             "|".join(docs) or "-"))
            doc_paths.update(topic_docs)
    for path in pinned:
        if path.startswith("dag/derivations/") and (TOPIC.search(path) or "/25_mub/" in path):
            doc_paths.add(path)
    # Review citations by basename are hints only; omit nonunique names across all Rust sources.
    names = collections.defaultdict(list)
    for path in rust:
        names[Path(path).name].append(path)
    mentions = collections.defaultdict(list)
    evidence = []
    for path in sorted(doc_paths):
        if not path.endswith((".md", ".json", ".yaml", ".tsv", ".jsonl")):
            continue
        lines = git("show", revision + ":" + path).decode("utf-8", errors="replace").splitlines()
        ids = set()
        for number, line in enumerate(lines, 1):
            ids.update(GRAPH_ID.findall(line))
            for word in set(RUST_NAME.findall(line)):
                if len(names[word]) == 1 and names[word][0] in selected:
                    mentions[names[word][0]].append(f"{path}#L{number}")
        evidence.append((path, pinned[path], ",".join(sorted(ids)) or "-"))
    rows = []
    for path, (reason, line, term, digest) in sorted(selected.items()):
        blob = pinned.get(path)
        version = revision if blob and hashlib.sha256(git("cat-file", "blob", blob)).hexdigest() == digest else "working tree"
        ids = "|".join(f"{i}.{key}" for i, key in sorted(direct[path]))
        rows.append((path, reason, line, term, version, digest, ids or "-", "|".join(mentions[path]) or "-"))
    dest = ROOT / PROJECT / "inventory"
    save(dest, "rust.tsv", tsv(("path", "selection", "first_topic_line", "matched_term", "version", "sha256",
                                "explicit_node_and_artifact_field", "review_mentions_by_unique_basename"), rows))
    dag_dir = ROOT / PROJECT / "_dag"
    save(dag_dir, "dag_nodes.tsv", tsv(("id", "bucket", "recorded_status", "title", "holds_on", "explicit_rust_paths",
                                        "existing_doc_refs"), sorted(subjects)))
    save(dag_dir, "dag_evidence.tsv", tsv(("path", "git_blob", "ids_printed_in_file"), evidence))
    return len(rust), len(rows), sum(bool(direct[p]) for p in selected), len(subjects), len(evidence)


def lean_map(revision):
    # The input list names the approved intake. source_map.tsv is purely an output.
    intake_file = ROOT / PROJECT / "inventory" / "lean_intake.txt"
    intake = set(intake_file.read_text(encoding="utf-8").splitlines())
    form = ROOT / "fm/lean/Math/MUB"
    rows = []
    libraries = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))["lean_lib"]
    library, = (lib for lib in libraries if lib["name"] == "MUB")
    active_mub_paths = {
        (Path(library["srcDir"]) / Path(*module.split(".")).with_suffix(".lean")).as_posix()
        for module in library["roots"]
    }
    mub_mathlib_libs = tomllib.loads((form / "lakefile.toml").read_text(encoding="utf-8"))["lean_lib"]
    mub_extras_paths = {
        (Path("fm/lean/Math/MUB") / Path(*module.split(".")).with_suffix(".lean")).as_posix()
        for lib in mub_mathlib_libs if lib["name"] == "MUBMathExtras"
        for module in lib.get("roots", [])
    }
    receipt = json.loads(git("show", revision + ":dag/derivations/integration/dita_torus_replay/DitaTorus.json"))
    signed = {receipt["source"]: receipt["source_sha256"], **receipt["import_closure"]}
    moves = json.loads((ROOT / "dag/derivations/lean_receipt_relocations.json").read_bytes())
    # Replay the discovery survey at its original and relocated editions. The
    # survey rows were retained in order when the live Lean paths moved.
    def survey(commit):
        raw = git("show", commit + ":lean4/MUB/inventory.tsv").decode("utf-8")
        return csv.DictReader(StringIO(raw), delimiter="\t")

    originals = survey("01b34a77066e94d1aab33bb08beca078c553d7f3")
    relocated_rows = survey("8d68b6ba59990dd1f1d8f6d2c7a3d8cf5671ab69")
    for original_row, row in zip(originals, relocated_rows, strict=True):
        path = row["source_path"]
        role = row["role"]
        if any(original_row[k] != row[k] for k in ("role", "matched_by", "first_matching_line")):
            raise ValueError(f"survey row mismatch for {path}")
        digest = hashlib.sha256(git("show", revision + ":" + original_row["source_path"])).hexdigest()
        if path in signed:
            assert digest == signed[path]
            status = "source-bound Dita receipt"
        elif role in {"historical or evidence", "challenge", "solution", "contract support"}:
            status = role if role == "historical or evidence" else "historical " + role
        elif original_row["source_path"].startswith("lean4/Tfqm/"):
            status = "TFQM source; inspect legacy imports and contracts"
        else:
            status = "inspect owning target, callers and MUB declaration"
        # Locate historical sources by their original module path, independently
        # of the generated TSV. Every relocated byte must match the survey pin.
        current = moves.get(path, relocate_project_path(path))
        original = ROOT / current
        if path in intake:
            intake.remove(path)
            relative = Path(original_row["source_path"]).relative_to("lean4")
            if path in signed:
                flat_name = (
                    "DitaTorus.lean"
                    if (relative.name == "DitaTorus.lean" and len(relative.parts) == 1)
                    else f"DitaTorus_{relative.name}"
                )
            elif relative.parts[0] == "Tfqm" and relative.parts[1:3] == ("Contract", "Challenge"):
                flat_name = f"Ref_Challenge{relative.name}"
            elif relative.parts[0] == "Tfqm" and relative.parts[1:3] == ("Contract", "Solution"):
                flat_name = (
                    "Ref_SolutionFqTensorLuRivalExclusion.lean"
                    if relative.name == "FqTensorLuRivalExclusion.lean"
                    else f"Solution{relative.name}"
                )
            elif relative.name in {"MUB.lean", "Mub6.lean", "AuditMub6Axioms.lean", "TargetA9Haagerup.lean"}:
                flat_name = f"Ref_{relative.name}"
            else:
                flat_name = relative.name
            candidate = form / flat_name
            current = candidate.relative_to(ROOT).as_posix()
            original = candidate
            if not candidate.is_file():
                raise ValueError(f"Relocated MUB source missing: {current}")
            digest = hashlib.sha256(candidate.read_bytes()).hexdigest()
            if path in signed:
                status = "registered under fm/lean/Math/MUB; " + status
            else:
                status = ("edition retained by source digest; " if path in moves else "historical package path retained; ") + status
        if path in moves and current != moves[path]:
            raise ValueError(f"MUB intake disagrees with the registered owner: {path}")
        if path not in signed and not original.is_file() and Path(current).is_relative_to("fm/lean/Archive"):
            flattened = ROOT / "fm/lean/Archive" / original.name
            if flattened.is_file() and hashlib.sha256(flattened.read_bytes()).hexdigest() == digest:
                original = flattened
                current = flattened.relative_to(ROOT).as_posix()
        if path not in signed and not original.is_file() and Path(current).is_relative_to("fm/lean/Math/MUB/Tfqm"):
            for prefix in ("Tfqm_", "RefTfqm_", ""):
                flat_tfqm = form / f"{prefix}{original.name}"
                if flat_tfqm.is_file():
                    original = flat_tfqm
                    current = flat_tfqm.relative_to(ROOT).as_posix()
                    break
        if path not in signed and not original.is_file() and any(
            Path(current).is_relative_to(d) for d in ("fm/lean/Tfqm", "fm/lean/ProofChecks/Tfqm", "fm/lean/Studies")
        ):
            flat_mub = form / original.name
            if flat_mub.is_file():
                original = flat_mub
                current = flat_mub.relative_to(ROOT).as_posix()
        if path not in signed and current in active_mub_paths:
            continue
        if path not in signed and current in mub_extras_paths and original.is_file():
            actual_digest = hashlib.sha256(original.read_bytes()).hexdigest()
            role = "active Mathlib MUB library"
            if actual_digest != digest:
                status = f"active Mathlib MUBMathExtras module; ported from legacy intake (survey sha256 {digest[:12]})"
                digest = actual_digest
            else:
                status = "active Mathlib MUBMathExtras module; byte-identical to legacy intake"
        if path not in signed:
            if not original.is_file():
                raise ValueError(f"MUB source missing: {current}")
            digest = hashlib.sha256(original.read_bytes()).hexdigest()
        rows.append((path, current, digest, role, status))
    if intake:
        raise ValueError(f"MUB intake absent from survey: {sorted(intake)}")
    relocated = {
        "AgreementMargin.lean",
        "CubeFibers.lean",
        "QuaternionicMUB6.lean",
        "TwoCirculant.lean",
    }
    first_edition = {
        "CenterLocus.lean": "new module; the Rust census supplies the rank hypotheses",
        "FramePotential.lean": "new module; the Rust census supplies the ensemble potential",
    }
    module_roles = {
        "ApproxTripleFloor.lean": "exact rank-16 Z[i, omega, sqrt(2), sqrt(5)] verification of the 1/40 rotated-triple (R, H, K) counterexample and witness state v below 409/2400",
        "CenterGramBridge.lean": "center Gram margin from supplied conditioning and preimage bounds",
        "CombinatorialGluing.lean": "polymorphic finite-family gluing combinatorics, two-element rigidity and supplied label-partition bounds",
        "ConditionalGap.lean": "core-only Lean 4.33.0 conditional gap witness (exists_dev_gt_two_eta, conditional_gap) for 126 rational readings with zero Gram defect and supplied ResidualLower (PR #1018, Q6-BOUND)",
        "DimensionTenStabilizer.lean": "dimension-10 antiunitary Clifford stabilizer identities over Z[i, omega_5] and rational fixed-locus half-dimension",
        "ExceptionalCorners.lean": "exceptional 800-corner R-invariant F6 vs Tao separation over Z[omega_6] and 225 oriented cross-ratios modulo 24 in the given order",
        "FiniteCornerReduction.lean": "generalized 3x3 invertible-block forced-corner reduction over Z with concrete witness and control",
        "ForcedRay.lean": "forced-rays 6-into-5 coloring pigeonhole, region-pair exclusion and local cover replacement",
        "FourierLandingBypass.lean": "parameterized 21-edge strict-pair enumeration, conditional Fourier-orbit pigeonhole and marker countermodels",
        "IsolatedLocus.lean": "equality count from supplied rank, evaluation and orbit bounds",
        "IsolatedWall.lean": "isolated wall, exact witness arithmetic and mixed-state control",
        "L1CellBisectionBridge.lean": "exact rational L1 projection weak duality, dual circulation pruning and weighted NSP positivity",
        "OpenAIFiniteBridge.lean": "finite OpenAI Entry 266/179 bridges, constructive N(6)>=3 over Z[zeta_12] (F_2 tensor F_3 in Z[zeta_6]), Tao countermodel, and Terms wrappers",
        "PrimePowerOddChar.lean": "q+1 MUB Weil-sum construction for a supplied odd finite field, unitary nontrivial character and nonzero cardinality in the star domain, with d=3, d=5 witnesses and Fin 2 char-2 conclusion countermodels",
        "QuartetLanding.lean": "quartet landing reduction of 4-MUB exclusion to one locally excluded edge per quartet",
        "QuaternionicObstructions.lean": "circle incidence, Cayley identities and rational physical-trace bounds",
        "SmallDimensionMUB.lean": "d=2 Z[i] 3-MUB, Clifton-Kent octahedral obstruction, d=3 inversion on the prescribed overlap table for normalized scaled integer rows and d=4 15-Pauli isotropic subspace partition",
        "SparseLanding.lean": "sparse landing combinatorics over rational bounds",
        "SparseLandingGeneral.lean": "generalized sparse NSP landing conditions",
        "TaoLaurentRing.lean": "universal EisensteinStarRing Tao balanced-mask Laurent norm, bit-mask-free row norm and scalar Int parity identities",
        "TensorComposition.lean": "bilinear Kronecker product uniqueness on Bool x Bool, tagged rival exclusion, local-unitary covariance failure and finite-dimensional Kronecker inner-product factorization",
        "TotalUnimodularity.lean": "totally unimodular rational incidence preservation",
        "TwoCirculant.lean": "moved and extended with odd-dilation and Jaswal Appendix A.2 algebraic bridges",
        "TwoProducts.lean": "unordered 2-product witness reduction and cross-edge exclusion",
        "WeylHeisenbergD6.lean": "d=6 Weyl-Heisenberg algebra over Z[zeta_6] and Z_6^2 CRT full-line cap=3 with z2z3 certification (Apache-2.0 derivative crediting Noah Erlwein / Invariant Systems)",
    }
    # Only the registered MUB library roots are active. Historical copies share the directory.
    for module in sorted(library["roots"]):
        file = ROOT / library["srcDir"] / Path(*module.split(".")).with_suffix(".lean")
        digest = hashlib.sha256(file.read_bytes()).hexdigest()
        current = file.relative_to(ROOT).as_posix()
        if file.name in relocated:
            rows.append(("lean4/MUB/" + file.name, current, digest, "active Omega MUB library",
                         module_roles.get(file.name, "moved; original module name retained")))
        else:
            original = "fm/lean/mub/MUB/" + file.name if file.name in first_edition else current
            note = first_edition.get(file.name) or module_roles.get(file.name, "registered MUB library module")
            rows.append((original, current, digest, "active Omega MUB library", note))
    oracle = form / "Tests_CubeFibersOracle.lean"
    current = oracle.relative_to(ROOT).as_posix()
    rows.append(("fm/lean/mub/tests/CubeFibersOracle.lean", current, hashlib.sha256(oracle.read_bytes()).hexdigest(),
                 "MUB conformance test", "standalone Lean replay of both moments over six-entry histograms"))
    forced_rays_archived = [
        (
            "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscripts/forced-rays/local-replacement/CheckColors.lean",
            form / "RefForcedRays_CheckColors.lean",
            "archived executable forced-rays numerical IO checker (color-class cosine check)",
        ),
        (
            "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscripts/forced-rays/local-replacement/region-pairs/CheckDirections.lean",
            form / "RefForcedRays_CheckDirections.lean",
            "archived executable forced-rays numerical IO checker (512-tick direction interval check)",
        ),
    ]
    for orig_rel, dest_path, note in forced_rays_archived:
        rows.append((orig_rel, dest_path.relative_to(ROOT).as_posix(),
                     hashlib.sha256(dest_path.read_bytes()).hexdigest(),
                     "historical or evidence", note))
    save(form, "source_map.tsv", tsv(("original_path", "current_path", "sha256", "role", "disposition"), rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", default=PIN, help="revision for the source archive and DAG")
    parser.add_argument("--archive-zip", type=Path, help="also export and verify the original corpus")
    parser.add_argument("--lfs-object", action="append", type=Path, default=[],
                        help="additional hydrated Git LFS file for the offline export")
    args = parser.parse_args()
    revision = git("rev-parse", "--verify", args.revision + "^{commit}").decode().strip()
    # The Lean survey records historical paths at its own pinned revision.
    lean_map(PIN)
    archived, distinct = source_register(revision, args.archive_zip, args.lfs_object)
    total, rust, direct, nodes, docs = rust_and_dag(revision)
    print(f"{archived} archived source paths, {distinct} distinct blobs; {rust} of {total} working Rust files "
          f"selected, {direct} with explicit DAG artifact fields; {nodes} candidate nodes, {docs} evidence files")


if __name__ == "__main__":
    main()

"""Compare the lookup snapshot to an immutable upstream Git tree. No release binary uses this tool."""
import argparse
import base64
import hashlib
import json
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPOSITORY = "dbccpage/anomalon"
REVISION = "9bd9ef0881e2b54fc9e1cd63a1c93159479fa78e"
ROOT = "omega_engine_pfp/infrastructure/yaml"
TREE = "d139f00cb7cd9969d006a79f5ef17adb33b52ffc"
STAGE_INDEX = "stages/README.md"
MODE_INDEX = "modes/modes_manifest.yaml"


def checked_blob(data, oid):
    header = b"blob " + str(len(data)).encode("ascii") + b"\0"
    if hashlib.sha1(header + data).hexdigest() != oid:
        raise ValueError("upstream Git blob differs: " + oid)
    return data.decode("utf-8")


def github_source():
    def api(path):
        return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPOSITORY}/git/{path}"]))
    tree = api("commits/" + REVISION)["tree"]["sha"]
    for name in ROOT.split("/"):
        entries = api("trees/" + tree)["tree"]
        tree = next(e["sha"] for e in entries if e["type"] == "tree" and e["path"] == name)
    if tree != TREE:
        raise ValueError("catalog root tree differs")
    listing = api(f"trees/{tree}?recursive=1")
    if listing["truncated"]:
        raise ValueError("upstream catalog inventory is truncated")
    files = {e["path"]: e["sha"] for e in listing["tree"] if e["mode"] == "100644"}

    def read(path):
        obj = api("blobs/" + files[path])
        return checked_blob(base64.b64decode(obj["content"]), files[path])
    return files, read


def local_source(repo):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args])
    if git("rev-parse", f"{REVISION}:{ROOT}").decode().strip() != TREE:
        raise ValueError("catalog root tree differs")
    files = {}
    for entry in git("ls-tree", "-rz", TREE).split(b"\0"):
        if entry:
            meta, path = entry.decode().split("\t", 1)
            mode, _, oid = meta.split()
            if mode == "100644":
                files[path] = oid

    def read(path):
        return checked_blob(git("cat-file", "blob", files[path]), files[path])
    return files, read


def stage_table(markdown):
    rows = {}
    for line in markdown.splitlines():
        if not re.match(r"^\| \d+ \|", line):
            continue
        number, dependencies, executor, seat = [cell.strip() for cell in line.strip("|").split("|")]
        index = int(number)
        if index in rows:
            raise ValueError(f"duplicate README row for stage {index}")
        requires = [] if dependencies == "none" else [int(i) for i in dependencies.split(",")]
        rows[index] = (requires, executor, None if seat == "none" else seat.strip("`"))
    if set(rows) != set(range(1, 12)):
        raise ValueError("incomplete README stage table")
    return rows


def stage_row(path, blob, data, table):
    i = data["stage"]
    file = path.removeprefix("stages/")
    if type(i) is not int or file != f"stage_{i}_{data['name']}.yaml":
        raise ValueError(f"stage id or name disagrees with {file}")
    requires, executor, seat = data["requires"], data["executor"], data.get("seat")
    if not isinstance(requires, list) or any(type(n) is not int for n in requires):
        raise ValueError(f"malformed prerequisites for {file}")
    if table.get(i) != (requires, executor, seat):
        raise ValueError(f"stage YAML disagrees with README: {file}")
    return {"id": i, "file": file, "requires": requires, "executor": executor, "seat_label": seat, "blob": blob}


def mode_rows(manifest, files):
    found = {}
    for mode in manifest["modes"]:
        i, file = mode["id"], mode["file"]
        if (type(i) is not int or i in found or not isinstance(file, str)
                or not re.fullmatch(rf"mode_{i:02d}_[a-z0-9_]+/contract\.yaml", file)
                or "modes/" + file not in files):
            raise ValueError(f"invalid, duplicate or unresolved mode: {i}")
        found[i] = {"id": i, "file": file, "blob": files["modes/" + file]}
    if set(found) != set(range(1, 21)):
        raise ValueError("incomplete mode index")
    return [found[i] for i in sorted(found)]


def extract(files, read):
    # PyYAML is only used during an explicit maintainer audit, never during replay.
    import yaml
    table = stage_table(read(STAGE_INDEX))
    stages = [stage_row(p, oid, yaml.safe_load(read(p)), table)
              for p, oid in files.items() if re.fullmatch(r"stages/stage_\d+_[a-z0-9_]+\.yaml", p)]
    stages.sort(key=lambda row: row["id"])
    if [row["id"] for row in stages] != list(range(1, 12)):
        raise ValueError("incomplete stage contracts")
    templates = {}
    for path, oid in files.items():
        match = re.fullmatch(r"prompts/templates/template_([a-z0-9_]+)\.yaml", path)
        if match:
            templates[match[1]] = {"file": path, "blob": oid}
    finite = "prompts/finite_qm/prompt_template.yaml"
    header = read(finite).splitlines()[0]
    match = re.fullmatch(r"schema_id: (omega\.pfp\.finite-qm\.prompt-template\.v2)", header)
    if not match or len(templates) != 12:
        raise ValueError("prompt catalog or finite-QM header differs")
    templates[match[1]] = {"file": finite, "blob": files[finite]}
    return {"repository": REPOSITORY, "revision": REVISION, "root": ROOT, "tree": TREE,
            "stage_index_blob": files[STAGE_INDEX], "mode_index_blob": files[MODE_INDEX],
            "templates": templates, "stages": stages,
            "modes": mode_rows(yaml.safe_load(read(MODE_INDEX)), files)}


def self_test():
    # Feed contradictory metadata to the same functions used by the maintainer audit.
    stage = {"stage": 2, "name": "ideation", "executor": "model", "requires": [1], "seat": "seat_begemot"}
    table = {2: ([1], "model", "seat_begemot")}
    stage_row("stages/stage_2_ideation.yaml", "fixture", stage, table)
    for key, different in [("requires", []), ("requires", [True]), ("executor", "host"), ("seat", None)]:
        try:
            stage_row("stages/stage_2_ideation.yaml", "fixture", {**stage, key: different}, table)
        except ValueError:
            continue
        raise ValueError(f"stage mismatch escaped the source check: {key}")
    modes = [{"id": i, "file": f"mode_{i:02d}_fixture/contract.yaml"} for i in range(1, 21)]
    files = {"modes/" + m["file"]: "fixture" for m in modes}
    mode_rows({"modes": modes}, files)
    for changed in [modes[:-1], modes + modes[:1], [{**modes[0], "file": modes[1]["file"]}, *modes[1:]]]:
        try:
            mode_rows({"modes": changed}, files)
        except ValueError:
            continue
        raise ValueError("mode mismatch escaped the source check")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--github", action="store_true", help="read the pinned upstream using gh")
    source.add_argument("--upstream-git", type=Path, help="read the pinned revision from a local anomalon clone")
    source.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    try:
        self_test()
        if args.self_test:
            print("source controls PASS: 4 stage disagreements and 3 mode mutations refused")
        else:
            result = extract(*(github_source() if args.github else local_source(args.upstream_git)))
            snapshot = json.loads((HERE / "source_catalog.json").read_text(encoding="utf-8"))
            if json.dumps(result, sort_keys=True) != json.dumps(snapshot, sort_keys=True):
                raise ValueError("snapshot differs from independently extracted catalog")
            print(f"source audit PASS: {REVISION}, 13 template references, 11 stages, 20 modes")
    except (KeyError, ValueError, StopIteration, ImportError, OSError, subprocess.SubprocessError) as error:
        raise SystemExit(f"source audit refused: {error}") from error

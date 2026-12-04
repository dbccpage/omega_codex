"""Kernel-replay a consecutive range of deposited matrix witnesses, one Lean module per addressed shard.

Run after building the package. By default each module is temporary. --emit keeps
the source, compiled module and input digests for each successful range. Intact
ranges are reused across retries and batch sizes. Each exported theorem exhibits a
matrix witness at the explicit source index. It includes the ten numerical checks.
"""

import argparse
from functools import lru_cache
from hashlib import sha256
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile

from witness_shards import COUNTS, SIZE, PACKAGE, DEPOSIT_SHA

ARCS = ("l0PosEast", "l0PosWest", "l0NegEast", "l0NegWest",
        "l1PosEast", "l1PosWest", "l1NegEast", "l1NegWest")
FIELDS = (
    "p.boundTo {a} {i} r",
    "MidpointBraRounding.roundCheck {a} r.mid p.a0 p.bounds.roundA",
    "MidpointBraRounding.deltaCheck r.lo r.mid r.hi p.bounds.roundA p.bounds.deltaA",
    "WitnessStages.firstCheck p r",
    "WitnessStages.secondCheck p r",
    "p.normChecks r",
    "p.measurementsCheck",
    "p.traceCheck",
    "p.quadCheck",
    "p.residualCheck r",
)


HEADER = """import MUBFullBridge.MatrixEvidenceRanges
import MUBFullBridge.CompactCoverData
import MUBFullBridge.MatrixEvidenceShard

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
"""


def axiom_guard(name):
    return f"""run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for dependency in (← Lean.collectAxioms ``{name}) do
    unless allowed.contains dependency do
      throwError "{name} has an unverified dependency: {{dependency}}"
#print axioms {name}"""


def cell_section(arc, index, source_only=False):
    first = index // SIZE * SIZE
    count = min(SIZE, COUNTS[arc] - first)
    file = f"arc-{arc:02d}/{first:06d}.mubws.zst"
    name = f"Arc{arc}Row{index}"
    use = "matrixShardSource%" if source_only else "matrixShardPayload%"
    proofs = {6: "Payload.derive_measurements _", 7: "Payload.derive_trace _",
              8: "Payload.derive_quadrics _"} if source_only else {}
    statements = "\n".join(
        f"private theorem h{k} : {s.format(a=arc, i=index)} = true := {proofs.get(k, 'by decide +kernel')}"
        for k, s in enumerate(FIELDS[:-1])
    )
    statements += f"\ncertifyPackedResidual p r {json.dumps(file)} {arc} {first} {count} {index} as h9"
    return f"""
namespace MUBFullBridge.MatrixEvidence.{name}
open CompactCover
private noncomputable def p : Payload :=
  {use} {json.dumps(file)} {arc} {first} {count} {index}
private noncomputable def r : Row :=
  (depositedRows% {arc} {index} 1 : List Row)[0]'(by decide +kernel)
{statements}

theorem checked : ∃ (p : Payload) (r : Row),
    {ARCS[arc]}.rows[{index}]? = some r ∧ Checked {arc} {index} p r :=
  ⟨p, r, rfl, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
{axiom_guard("checked")}
end MUBFullBridge.MatrixEvidence.{name}
"""


def joined(proofs):
    if not proofs:
        raise ValueError("empty proof range")
    while len(proofs) > 1:
        proofs = [f"(range_join {proofs[k]} {proofs[k+1]})" if k+1 < len(proofs)
                  else proofs[k] for k in range(0, len(proofs), 2)]
    return proofs[0]


def label(arc, first, stop):
    return f"Arc{arc}Rows{first}To{stop-1}"


def shard_section(arc, first, stop):
    ns = f"MUBFullBridge.MatrixEvidence.{label(arc, first, stop)}"
    proofs = [f"(range_single MUBFullBridge.MatrixEvidence.Arc{arc}Row{i}.checked)"
              for i in range(first, stop)]
    return f"""
namespace {ns}
open CompactCover
theorem checked : RangeChecked {ARCS[arc]}.rows {arc} {first} {stop} :=
  {joined(proofs)}
{axiom_guard("checked")}
end {ns}
"""


def source_text(arc, first, stop, source_only):
    header = HEADER
    if source_only or arc != 0 or stop > 2:
        header = header.replace("set_option Elab.async",
                                "import MUBFullBridge.MatrixEvidencePackedReplay\n\nset_option Elab.async")
    parts = []
    for index in range(first, stop):
        if arc == 0 and not source_only and index == 0:
            header = header.replace("set_option Elab.async", "import MUBFullBridge.MatrixEvidenceBinding\n\nset_option Elab.async")
            parts.append("""
namespace MUBFullBridge.MatrixEvidence.Arc0Row0
open CompactCover
theorem checked : ∃ (p : Payload) (r : Row), l0PosEast.rows[0]? = some r ∧ Checked 0 0 p r :=
  ⟨firstPayload, firstRow, first_is_deposited, first_checked⟩
""" + axiom_guard("checked") + "\nend MUBFullBridge.MatrixEvidence.Arc0Row0\n")
        elif arc == 0 and not source_only and index == 1:
            header = header.replace("set_option Elab.async", "import MUBFullBridge.MatrixEvidenceNeighbor\n\nset_option Elab.async")
        else:
            parts.append(cell_section(arc, index, source_only))
    return header + "".join(parts) + shard_section(arc, first, stop)


@lru_cache(maxsize=4096)
def _digest_file(path, _stat_key):
    return sha256(path.read_bytes()).hexdigest()


def digest(path):
    st = path.stat()
    return _digest_file(path, (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns))


def dependency_key(arc, first, stop, source_only):
    return (source_only or arc != 0 or stop > 2, arc == 0 and not source_only and first == 0,
            arc == 0 and not source_only and first <= 1 < stop)


def inputs_digest(arc, first, stop, source_only):
    local_import = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?"
                              r"((?:MUBFullBridge|MUB)\.[A-Za-z0-9_.]+)", re.MULTILINE)
    pending = ["MUBFullBridge.MatrixEvidenceRanges", "MUBFullBridge.CompactCoverData",
               "MUBFullBridge.MatrixEvidenceShard"]
    uses_packed, uses_first, uses_second = dependency_key(arc, first, stop, source_only)
    if uses_packed:
        pending.append("MUBFullBridge.MatrixEvidencePackedReplay")
    if uses_first:
        pending.append("MUBFullBridge.MatrixEvidenceBinding")
    if uses_second:
        pending.append("MUBFullBridge.MatrixEvidenceNeighbor")
    paths = set()
    while pending:
        name = pending.pop()
        anchor = PACKAGE if name.startswith("MUBFullBridge.") else PACKAGE.parent
        path = (anchor / Path(*name.split("."))).with_suffix(".lean")
        if path not in paths:
            paths.add(path)
            pending.extend(local_import.findall(path.read_text()))
    inputs = sorted(paths) + [PACKAGE / k for k in ("lean-toolchain", "lake-manifest.json")]
    summary = sha256()
    for path in inputs:
        summary.update(str(path.relative_to(PACKAGE.parent)).encode() + b"\0")
        summary.update(bytes.fromhex(digest(path)))
    if digest(PACKAGE / "certs/v_eq_iu_compact_cover.json") != DEPOSIT_SHA:
        raise ValueError("scalar deposit differs from the pinned input")
    summary.update(bytes.fromhex(DEPOSIT_SHA))
    return summary.hexdigest()


def evidence_file(arc, index):
    return PACKAGE / "certs/matrix_evidence" / f"arc-{arc:02d}/{index//SIZE*SIZE:06d}.mubws.zst"


def run_lean(directory, name, content):
    directory = directory.resolve()
    target = directory / "WaveAMatrixReceipts"
    target.mkdir(parents=True, exist_ok=True)
    source = target / f"{name}.lean"
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(directory), env.get("LEAN_PATH", "")]).rstrip(os.pathsep)
    with tempfile.TemporaryDirectory(dir=target) as temporary:
        temporary = Path(temporary)
        tmp = temporary / "WaveAMatrixReceipts" / source.name
        tmp.parent.mkdir()
        tmp.write_text(content, encoding="utf-8")
        obj = tmp.with_suffix(".olean")
        subprocess.run(["lake", "env", "lean", "-j1", f"--root={temporary}", "-o", str(obj),
                        str(tmp)], cwd=PACKAGE, env=env, check=True)
        tmp.replace(source)
        obj.replace(source.with_suffix(".olean"))
    return source


def check_range(directory, arc, first, stop, source_only, inputs):
    name = label(arc, first, stop)
    content = source_text(arc, first, stop, source_only)
    shard = evidence_file(arc, first)
    sha = digest(shard)
    source = directory / "WaveAMatrixReceipts" / f"{name}.lean"
    receipt = source.with_suffix(".receipt.json")
    obj = source.with_suffix(".olean")
    expected = {"arc": arc, "first": first, "stop": stop, "source_only": source_only,
                "inputs_sha256": inputs, "shard_sha256": sha,
                "source_sha256": sha256(content.encode()).hexdigest()}
    if receipt.is_file() and source.is_file() and obj.is_file():
        try:
            info = json.loads(receipt.read_text())
        except ValueError:
            info = {}
        if (isinstance(info, dict) and all(info.get(k) == v for k,v in expected.items())
                and digest(source) == expected["source_sha256"] and digest(obj) == info.get("olean_sha256")):
            return False
    run_lean(directory, name, content)
    if digest(shard) != sha or inputs_digest(arc, first, stop, source_only) != inputs:
        raise ValueError(f"replay inputs changed while checking {name}")
    info = dict(expected, olean_sha256=digest(obj))
    temporary = receipt.with_suffix(".tmp")
    temporary.write_text(json.dumps(info, sort_keys=True) + "\n", encoding="utf-8")
    temporary.replace(receipt)
    return True


def plan(directory, arc, start, end, batch_size, source_only):
    existing = []
    if directory:
        folder = directory / "WaveAMatrixReceipts"
        for receipt in folder.glob(f"Arc{arc}Rows*To*.receipt.json"):
            match = re.fullmatch(rf"Arc{arc}Rows(\d+)To(\d+)\.receipt\.json", receipt.name)
            if not match:
                raise ValueError(f"invalid range filename: {receipt}")
            left, last = map(int, match.groups())
            right = last+1
            if not 0 <= left < right <= COUNTS[arc] or left//SIZE != last//SIZE:
                raise ValueError(f"invalid receipt interval: {receipt}")
            try:
                mode = json.loads(receipt.read_text())["source_only"]
            except (ValueError, KeyError, TypeError):
                mode = source_only
            existing.append((left, right, mode if type(mode) is bool else source_only))
    existing.sort()
    if any(a[1] > b[0] for a,b in zip(existing, existing[1:])):
        raise ValueError("overlapping existing receipts")
    i = start
    for left, right, mode in existing + [(end, end, source_only)]:
        while i < min(end, left):
            stop = min(end, left, i+batch_size, (i//SIZE+1)*SIZE)
            yield i, stop, source_only
            i = stop
        if i >= end:
            break
        if left <= i < right:
            yield left, right, mode
            i = right


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arc", type=int, choices=range(len(ARCS)))
    parser.add_argument("start", type=int)
    parser.add_argument("count", type=int, nargs="?", default=1)
    parser.add_argument("--batch-size", type=int, default=SIZE, metavar="1..64",
                        help="maximum cells per compiled module (default 64)")
    parser.add_argument("--emit", type=Path, help="save successful Lean sources in this directory")
    parser.add_argument("--source-only", action="store_true",
                        help="derive H, T and Q by definition for new ranges")
    args = parser.parse_args()
    if not 1 <= args.batch_size <= SIZE:
        parser.error("batch size must be between 1 and 64")
    if args.start < 0 or args.count < 1 or args.start + args.count > COUNTS[args.arc]:
        parser.error("range outside the deposited arc")
    for first, stop, mode in plan(args.emit, args.arc, args.start, args.start+args.count,
                                  args.batch_size, args.source_only):
        inputs = inputs_digest(args.arc, first, stop, mode)
        if args.emit:
            checked = check_range(args.emit, args.arc, first, stop, mode, inputs)
        else:
            with tempfile.TemporaryDirectory() as temporary:
                checked = check_range(Path(temporary), args.arc, first, stop, mode, inputs)
        verb = "Kernel-replayed" if checked else "Reused"
        print(f"{verb} arc {args.arc}, rows {first} through {stop-1}.", flush=True)



if __name__ == "__main__":
    main()

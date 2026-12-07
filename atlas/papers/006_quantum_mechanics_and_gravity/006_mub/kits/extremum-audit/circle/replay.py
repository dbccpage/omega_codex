"""Rebuild the seam experiment from the specified Omega Codex source tree."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
from fractions import Fraction as Q
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
PINS = {
    "archive_io.rs": "e351204dc23ce4c9f0d698a36d2535d2445ee7e98348604499ea91c6421e822b",
    "quaternionic_obstructions/mod.rs": "a6a56b841d9d29cca19ccf9deb0834ded54c16abb147a2ca253800fae11f9d11",
    "quaternionic_obstructions/circles.rs": "6f40e84e25f7e213233eb442c6a002db6c5b6956fbed20ad088f9c6b089590e6",
    "quaternionic_obstructions/circles_compact_cover.rs": "5a9d28b52fc089864bf2abe081fe1d810aea432dbb2aec998ed85778cdb037d6",
    "quaternionic_obstructions/pluecker_kernel.rs": "4f41ae2f7098800e9b7f54e6d24013cc56988e4a3ec8135e094d6a9930964c3a",
}
COVER = "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/lean4/v_eq_iu_compact_cover.json"
COVER_SHA = "db548f56be67ffd6f3a056a890d1b49293d6d1cb3cd10ac53b8420cdde716ca7"
MANIFEST = """[package]
name = "circle_seam_probe"
version = "0.1.0"
edition = "2021"
[workspace]
[profile.release]
overflow-checks = true
[dependencies]
flate2 = "=1.1.10"
num-bigint = "=0.4.8"
num-rational = "=0.4.2"
num-traits = "=0.2.19"
serde = {version = "=1.0.229", features = ["derive"]}
serde_json = "=1.0.154"
sha2 = "=0.10.9"
"""


def bound_input(path, digest):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"wrong pinned bytes for {path}")
    return raw


def prepare(repo, work):
    source = repo / "code/rust/math/mub"
    for name, sha in PINS.items():
        text = bound_input(source / name, sha).decode()
        if name.endswith("/mod.rs"):
            for module in ("fixed_pair", "pairs", "regular"):
                text = text.replace(f"pub mod {module};\n", "")
        if name.endswith("/circles_compact_cover.rs"):
            # Three guards reserve strictly positive width for production cover leaves.
            # On a singleton the midpoint is the point and its exact Cayley chord is zero.
            # Every positive-width branch and all subsequent proof arithmetic are identical.
            guard = "if t_lo >= t_hi {"
            if text.count(guard) != 3:
                raise ValueError("unexpected upstream interval guards")
            text = text.replace(guard, "if t_lo > t_hi || (t_lo == t_hi && t_mid != t_lo) {", 1)
            text = text.replace(guard, "if t_lo > t_hi {")
        dst = work / "src" / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(text)
    shutil.copyfile(HERE / "probe.rs", work / "src/main.rs")
    (work / "Cargo.toml").write_text(MANIFEST)
    shutil.copyfile(HERE / "Cargo.lock", work / "Cargo.lock")


def pt(row, field):
    return Q(int(row[field + "_num"]), int(row[field + "_den"]))


def arc_key(arc):
    return f"{arc['l']},{arc['sign']},{arc['chart']}"


def check_archived_cover(repo):
    path = repo / "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code/python/circle_cover.py"
    bound_input(path, "b5f8d7da68d076b9374bae40e64964929d1984b13164cbe5bd7281b545ac925c")
    spec = importlib.util.spec_from_file_location("archived_circle_cover", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.replay(repo / COVER)


def jobs_for(archive):
    jobs = []
    splits = {}
    merges = {}
    arc_extrema = []
    def add(label, arc, lo, hi, optional=False):
        jobs.append(dict(label=label, l=arc["l"], sign=arc["sign"], chart=arc["chart"],
                         lo=str(lo), hi=str(hi), optional=optional))

    for arc in archive["arcs"]:
        rows = arc["subintervals"]
        key = arc_key(arc)
        j = max(range(len(rows)), key=lambda i: Q(rows[i]["cube_upper_norm"]))
        row = rows[j]
        arc_extrema.append(dict(component=key, leaves=len(rows), index=j, lo=str(pt(row, "t_lo")),
                                hi=str(pt(row, "t_hi")), upper=row["cube_upper_norm"]))
        for endpoint, leaf in [(-1, rows[0]), (1, rows[-1])]:
            e = Q(endpoint)
            width = pt(leaf, "t_hi") - pt(leaf, "t_lo")
            for scale in (0, 1, 64):
                far = e if not scale else e - endpoint * width / scale
                add(f"endpoint:{key}:{endpoint}:{scale}", arc, min(e, far), max(e, far))
        for numerator in range(-3, 4):
            t = Q(numerator, 4)
            add(f"interior:{key}:{t}", arc, t, t)

        for i, row in enumerate(rows):
            if Q(row["cube_upper_norm"]) > Q("0.1249"):
                lo, hi = pt(row, "t_lo"), pt(row, "t_hi")
                middle = (lo + hi) / 2
                label = f"split:{key}:{i}"
                splits[key, i] = (label+":left", label+":right")
                add(label+":left", arc, lo, middle)
                add(label+":right", arc, middle, hi)

        # In each end window of 128 old leaves, pair consecutive leaves from
        # the window start, then try the eight pairs with smallest old maximum.
        for start in (0, len(rows)-128):
            possible = [(max(Q(rows[i]["cube_upper_norm"]), Q(rows[i+1]["cube_upper_norm"])), i)
                        for i in range(start, start+127, 2)]
            for _, i in sorted(possible)[:8]:
                label = f"merge:{key}:{i}"
                merges[key, i] = label
                add(label, arc, pt(rows[i], "t_lo"), pt(rows[i+1], "t_hi"), optional=True)
    extremum = max(arc_extrema, key=lambda a: Q(a["upper"]))
    arc = next(a for a in archive["arcs"] if arc_key(a) == extremum["component"])
    lo, hi = Q(extremum["lo"]), Q(extremum["hi"])
    midpoint, half = (lo+hi)/2, (hi-lo)/2
    for scale in (1, 2, 4, 16, 256, 0):
        radius = half/scale if scale else Q(0)
        add(f"same-midpoint:{scale}", arc, midpoint-radius, midpoint+radius)
    return jobs, splits, merges, arc_extrema


def stitch(archive, splits, merges, proofs):
    # Mark every consumed archived address at most once. A failed candidate
    # contributes no replacement. Recheck each replacement's whole interval.
    accepted_merges = {k: label for k,label in merges.items() if label in proofs}
    consumed = set()
    for (key, i), label in accepted_merges.items():
        for address in ((key, i), (key, i+1)):
            if address in consumed or address in splits:
                raise ValueError(f"overlapping replacement at {address}")
            consumed.add(address)
    consumed.update(splits)
    arcs = []
    original_count = split_count = merge_count = kept_count = 0
    maxima = {}
    retained_hash = hashlib.sha256()
    def record(class_, value):
        maxima[class_] = max(maxima.get(class_, Q(0)), value)

    for arc in archive["arcs"]:
        key = arc_key(arc)
        rows = arc["subintervals"]
        original_count += len(rows)
        i, prior, n, maximum = 0, Q(-1), 0, Q(0)
        while i < len(rows):
            address = (key, i)
            first = pt(rows[i], "t_lo")
            if first != prior:
                raise ValueError(f"archived gap before {address}")
            if address in accepted_merges:
                outputs = [proofs[accepted_merges[address]]]
                final = pt(rows[i+1], "t_hi")
                if pt(rows[i], "t_hi") != pt(rows[i+1], "t_lo"):
                    raise ValueError("nonadjacent merge")
                kind = "merged"
                merge_count += 1
                i += 2
            elif address in splits:
                outputs = [proofs[label] for label in splits[address]]
                final = pt(rows[i], "t_hi")
                kind = "split"
                split_count += 1
                i += 1
            else:
                if address in consumed:
                    raise ValueError(f"overlooked old replacement at {address}")
                final = pt(rows[i], "t_hi")
                cap = Q(rows[i]["cube_upper_norm"])
                record("unchanged", cap)
                retained_hash.update((json.dumps([key, i, rows[i]], separators=(",",":"), sort_keys=True)+"\n").encode())
                maximum = max(maximum, cap)
                prior = final
                n += 1
                kept_count += 1
                i += 1
                continue
            for proof in outputs:
                lo,hi = Q(proof["t_lo"]),Q(proof["t_hi"])
                cap = Q(proof["cube_upper_norm"])
                if arc_key(proof)!=key or lo!=prior or not lo<hi or not 0<=cap<Q(1,8):
                    raise ValueError(f"incorrect replacement at {address}")
                record(kind,cap)
                maximum=max(maximum,cap)
                prior = hi
                n += 1
            if prior != final:
                raise ValueError(f"replacement has different endpoint at {address}")
        if prior != 1:
            raise ValueError(f"unfinished chart {key}")
        arcs.append(dict(component=key, leaves=n, upper=str(maximum)))
    counts = dict(original=original_count, split_old=split_count, split_new=2*split_count,
                  merge_candidates=len(merges), merge_accepted=merge_count,
                  merge_refused=len(merges)-merge_count, merged_old=2*merge_count,
                  merged_new=merge_count, unchanged=kept_count,
                  final=sum(a["leaves"] for a in arcs))
    if counts["final"] != original_count + split_count - merge_count:
        raise ValueError("replacement count mismatch")
    return dict(counts=counts, unchanged_rows_sha256=retained_hash.hexdigest(), maxima={k:str(v) for k,v in maxima.items()},
                global_upper=str(max(maxima.values())), arcs=arcs,
                splits=[dict(arc=k[0], old_index=k[1], replacements=labels) for k,labels in splits.items()],
                merges=[dict(arc=k[0], old_indices=[k[1],k[1]+1], replacement=label)
                        for k,label in accepted_merges.items()])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--output", type=Path, default=HERE / "results.json")
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--verify", action="store_true", help="reject if the stored output differs from a complete replay")
    args = parser.parse_args()
    repo,work=args.repo.resolve(),args.work.resolve()
    prepare(repo,work)
    if args.prepare_only:
        return
    archive=json.loads(bound_input(repo/COVER,COVER_SHA))
    archived_replay=check_archived_cover(repo)
    jobs,splits,merges,extrema=jobs_for(archive)
    lines="".join(json.dumps(row)+"\n" for row in jobs)
    cmd=["cargo","run","--quiet","--release","--locked","--manifest-path",str(work/"Cargo.toml")]
    execution=subprocess.run(cmd,input=lines,capture_output=True,text=True)
    if execution.returncode:
        raise SystemExit(execution.stderr)
    rows=[json.loads(line) for line in execution.stdout.splitlines()]
    if [r["label"] for r in rows]!=[j["label"] for j in jobs]:
        raise ValueError("probe response mismatch")
    # Recompile the positive-width checks against the byte-for-byte source
    # of the published proposer and verifier, without the singleton extension.
    original = "quaternionic_obstructions/circles_compact_cover.rs"
    (work/"src"/original).write_bytes(bound_input(repo/"code/rust/math/mub"/original, PINS[original]))
    pos = [(j,r) for j,r in zip(jobs,rows) if Q(j["lo"])<Q(j["hi"])]
    raw = "".join(json.dumps(j)+"\n" for j,_ in pos)
    clean = subprocess.run(cmd,input=raw,capture_output=True,text=True)
    if clean.returncode:
        raise SystemExit(clean.stderr)
    if [json.loads(line) for line in clean.stdout.splitlines()] != [r for _,r in pos]:
        raise ValueError("pristine positive-width replay differed")
    proofs={}
    for job,row in zip(jobs,rows):
        if "refusal" in row:
            if not job["optional"]:
                raise ValueError(f"refused mandatory interval {row['label']}")
            continue
        p=row["proof"]
        if (arc_key(p)!=arc_key(job) or Q(p["t_lo"])!=Q(job["lo"]) or Q(p["t_hi"])!=Q(job["hi"])
            or p["obstruction_kind"]!="Cubic" or not 0<=Q(p["cube_upper_norm"])<Q(1,8)):
            raise ValueError(f"bad proof for {job}")
        proofs[row["label"]]=p
    for arc in archive["arcs"]:
        key=arc_key(arc)
        for endpoint,leaf in [(-1,arc["subintervals"][0]),(1,arc["subintervals"][-1])]:
            if Q(proofs[f"endpoint:{key}:{endpoint}:1"]["cube_upper_norm"])!=Q(leaf["cube_upper_norm"]):
                raise ValueError("endpoint-adjacent leaf disagrees with the archive")
    if Q(proofs["same-midpoint:1"]["cube_upper_norm"])!=Q(archive["worst_cube_upper_norm"]):
        raise ValueError("worst original leaf disagrees with archive")
    seam=[]
    for l in (0,1):
        for sign in (1,-1):
            endpoints=[]
            for t in (-1,1):
                east=proofs[f"endpoint:{l},{sign},East:{t}:0"]
                west=proofs[f"endpoint:{l},{sign},West:{-t}:0"]
                if east["cube_upper_norm"]!=west["cube_upper_norm"]:
                    raise ValueError("seam representatives disagree")
                endpoints.append(east["cube_upper_norm"])
            interior=[(Q(p["cube_upper_norm"]),k) for k,p in proofs.items() if k.startswith(f"interior:{l},{sign},")]
            amount,key=max(interior)
            if amount<=max(map(Q,endpoints)):
                raise ValueError("sample does not separate interior from seams")
            seam.append(dict(l=l,sign=sign,east_minus=endpoints[0],east_plus=endpoints[1],
                             interior_witness=key,interior_upper=str(amount)))
    refined=stitch(archive,splits,merges,proofs)
    same=[dict(width_fraction=("0" if not scale else str(Q(1,scale))), upper=proofs[f"same-midpoint:{scale}"]["cube_upper_norm"])
          for scale in (1,2,4,16,256,0)]
    report=dict(source="c4ab577e0b439645a0b7fcb53dab04fa0c7441f6",cover_sha256=COVER_SHA,
                pristine_positive_width_cases=len(pos), producer_source_sha256=PINS,
                archived_scalar_replay=archived_replay, original_global_upper=archive["worst_cube_upper_norm"],
                original_arc_extrema=extrema, seam_and_interior=seam, fixed_midpoint=same, refinement=refined,
                records=rows)
    content = (json.dumps(report,separators=(",",":"),sort_keys=True)+"\n").encode()
    if args.verify:
        if args.output.read_bytes() != content:
            raise ValueError("stored seam receipt differs from the complete replay")
    else:
        args.output.write_bytes(content)
    print(json.dumps(dict(counts=refined["counts"],maxima=refined["maxima"],global_upper=refined["global_upper"])))


if __name__=="__main__":
    main()

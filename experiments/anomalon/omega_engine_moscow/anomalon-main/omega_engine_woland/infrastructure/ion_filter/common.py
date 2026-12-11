from pathlib import Path
import hashlib, json, os

ROOT = Path(__file__).resolve().parents[3]
EXPERIMENT = ROOT / "omega_engine_woland/experiments/kcsa_binding_v1"


def canonical(value):
    return json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False
    ).encode("utf8")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(Path(path).read_bytes())


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        raise ValueError("EVIDENCE_ALREADY_EXISTS:" + str(path))
    temporary = path.with_name(path.name + ".tmp-" + str(os.getpid()))
    with temporary.open("xb") as stream:
        stream.write(canonical(value))
        stream.flush()
        os.fsync(stream.fileno())
    # Same process is the sole writer and the destination was checked above.
    temporary.rename(path)


def source_paths():
    return sorted(
        [
            *Path(__file__).parent.glob("*.py"),
            ROOT / "omega_engine/crates_rs/omega_chemistry/src/ion_filter.rs",
            ROOT / "omega_engine/crates_rs/omega_chemistry/src/ion_filter_cli.rs",
        ]
    )


def source_hashes():
    return {p.relative_to(ROOT).as_posix(): digest(p.read_bytes()) for p in source_paths()}


def verify_frozen(run):
    manifest = read(run / "manifest.json")
    expected = manifest.pop("manifest_digest")
    if digest(canonical(manifest)) != expected:
        raise ValueError("MANIFEST_DIGEST_MISMATCH")
    if manifest["sources"] != source_hashes():
        raise ValueError("SOURCE_BINDING_MISMATCH")
    for name, expected_hash in manifest["artifacts"].items():
        p = (run / name).resolve()
        if not p.is_relative_to(run.resolve()) or digest(p.read_bytes()) != expected_hash:
            raise ValueError("ARTIFACT_BINDING_MISMATCH:" + name)
    manifest["manifest_digest"] = expected
    return manifest

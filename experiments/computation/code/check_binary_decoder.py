"""Compare the two published binary decoders on a two-letter alphabet."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
LEAN_MODULE = "lean4/Computation/BinaryCoding.lean"
RUST_MODULE = "code/rust/src/genesis_tm/genesis_tm.rs"


def checked_lines(repo, path, digest):
    source = repo / path
    if not source.is_file():
        with (ROOT / "source_inventory.jsonl").open(encoding="utf-8") as inventory:
            row = next(row for line in inventory if (row := json.loads(line))["path"] == path)
        source = Path(row["location"])
    raw = source.read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"Source bytes changed: {path}")
    return raw.decode("utf-8-sig").splitlines()


def main():
    repo = Path(json.loads((ROOT / "computation_dag.json").read_bytes())["source_root"])
    lean = checked_lines(repo, LEAN_MODULE, "9eb12f8597241e1679e806b990ce08ece9b927d60ccf29b36e1b5c1676661702")
    rust = checked_lines(repo, RUST_MODULE, "534229c42ad1e7517968c45c47733da0f778e643e20aff08985cbbfe6b5d99f6")
    spans = [(36, 38), (41, 43), (157, 157), (160, 160), (163, 163), (178, 185), (188, 188)]
    definitions = "\n".join("\n".join(lean[a - 1:b]) for a, b in spans)
    examples = """
def indexBit (b : Bool) : Nat := if b then 1 else 0
def lookupBit : Nat → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none
#guard encWord 2 indexBit [false] == [false, false]
#guard decWord 2 lookupBit [false, false] == some [false]
#guard decWord 2 lookupBit [false] == some [false]
#guard decWord 2 lookupBit [false, true] == none
"""
    subprocess.run(["lean", "--stdin"], input=definitions + "\n" + examples,
                   cwd=ROOT.parents[1], encoding="utf-8", check=True)
    rust_cases = """
fn main() {
    assert_eq!(code_width(2), 2);
    assert_eq!(encode_binary(2, &[0]), vec![false, false]);
    assert_eq!(decode_binary(2, &[false, false]), Some(vec![0]));
    assert_eq!(decode_binary(2, &[false]), None);
    assert_eq!(decode_binary(2, &[false, true]), None);
}
"""
    with tempfile.TemporaryDirectory() as directory:
        probe = Path(directory) / "codec.rs"
        exe = Path(directory) / "codec.exe"
        probe.write_text("\n".join(rust[640:671]) + "\n" + rust_cases, encoding="utf-8")
        subprocess.run(["rustc", "--edition", "2021", str(probe), "-o", str(exe)], check=True)
        subprocess.run([str(exe)], check=True)
    print(json.dumps({"alphabet_size": 2, "width": 2, "full_zero_block": "both decode zero",
                      "short_zero_block": {"Lean": [0], "Rust": None},
                      "index_two_block": "both reject", "authority_effect": "None"}))


if __name__ == "__main__":
    main()

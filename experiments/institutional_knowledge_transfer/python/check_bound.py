"""Replay the separate, dependency-free Rust cross-check with a disposable binary."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

OUT = Path(__file__).resolve().parents[1]
ROOT = OUT.parents[1]

def run():
    source = OUT / 'rust/conflict_check.rs'
    with TemporaryDirectory() as temporary:
        binary = Path(temporary) / ('conflicts.exe' if os.name == 'nt' else 'conflicts')
        subprocess.run(['rustc', '--edition=2021', str(source), '-o', str(binary)], check=True)
        result = json.loads(subprocess.check_output([str(binary)], text=True))
    expected = dict(relations=256, decoder_coloring_comparisons=768, triangle_alphabet=3,
                    full_view_alphabet=2, radius_one_binary_triple_centres=2)
    if result != expected:
        raise ValueError(result)
    return dict(command='rustc --edition=2021 rust/conflict_check.rs -o <temp>/conflicts; <temp>/conflicts',
                scope='Every subset of the 2 x 2 x 2 ternary relation; alphabets of size 1, 2, 3. Explicit triangle and all binary length-three radius-one codebooks.',
                revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                toolchain=subprocess.check_output(['rustc', '-V'], text=True).strip(),
                source=source.relative_to(ROOT).as_posix(),
                sha256=hashlib.sha256(source.read_bytes()).hexdigest(), exit_code=0, result=result)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    receipt = OUT / 'receipts/bound.json'
    actual = run()
    if args.record:
        receipt.parent.mkdir(exist_ok=True)
        receipt.write_text(json.dumps(actual, indent=2) + '\n', encoding='utf-8')
    else:
        old = json.loads(receipt.read_text('utf-8'))
        for key in ('scope', 'sha256', 'result', 'exit_code'):
            if old[key] != actual[key]:
                raise ValueError(key)
    print(json.dumps(actual['result']))

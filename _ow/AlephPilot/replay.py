"""Usage: python /path/to/kit/replay.py /path/to/omega_codex
Run in a fresh empty directory with Lean 4.33.0 on PATH. Trusted sources only.
"""
import os, sys, subprocess, json, csv
from pathlib import Path
kit=Path(__file__).resolve().parent
root=Path(sys.argv[1]).resolve()
def run(*args,**kwargs):
    subprocess.run(args,check=True,**kwargs)
with open('build.log','w') as log:
    run(sys.executable,kit/'build_sample.py',root/'fm/lean',stdout=log,stderr=subprocess.STDOUT)
os.environ['LEAN_PATH']=str(Path('out').resolve())
objects=sorted(Path('out').rglob('*.olean'))
assert len(objects)==39
with open('decl.jsonl','wb') as rows:
    run('lean','--run',kit/'Export.lean',*objects,stdout=rows)
with open('decl.jsonl','rb') as rows:
    run(sys.executable,kit/'detect.py',stdin=rows)
run(sys.executable,kit/'check.py')
with open('bridge.log','wb') as log:
    run('lean',kit/'Bridge.lean',stdout=log)
run(sys.executable,kit/'reconcile.py')
run(sys.executable,kit/'verify.py')

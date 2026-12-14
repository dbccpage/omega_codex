"""Small reproducible slice only. Run from a fresh directory."""
from pathlib import Path
from graphlib import TopologicalSorter
import sys, os, re, hashlib, json, subprocess
kit = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve()
out = Path('out').resolve()
out.mkdir(exist_ok=False)
os.environ['LEAN_PATH'] = str(out)
assert 'version 4.33.0,' in subprocess.check_output(['lean','--version'],text=True)
records, graph = {},{}
for p, expected in json.loads((kit/'sources.json').read_text()):
    data = (root/p).read_bytes()
    digest = hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
    if digest != expected: raise ValueError(p+' changed')
    sub = '' if p.startswith('Aleph/') else ('Math' if Path(p).stem in ('StageRefinement','ObserverPairs','RelativeCompression') else 'Math/InformationTheory')
    rel = Path(p).relative_to(sub)
    name = '.'.join([*rel.parts[:-1], ('«'+rel.stem+'»') if '.' in rel.stem else rel.stem])
    records[name] = (root/sub,rel, out/rel.with_suffix('.olean'))
    graph[name] = [x for x in re.findall(r'^import (\S+)',data.decode(),re.M) if x != 'Std']
for name in TopologicalSorter(graph).static_order():
    cwd,rel,obj = records[name]
    obj.parent.mkdir(parents=True,exist_ok=True)
    print(name,flush=True)
    subprocess.run(['lean','-o',obj,rel],cwd=cwd,check=True)

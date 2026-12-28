import tempfile, shutil, subprocess, json, sys
from pathlib import Path
with tempfile.TemporaryDirectory(dir='.') as tmp:
    d=Path(tmp)
    for p in ['review.py','prompt.md','GOALS.md','openrouter_review.py']:shutil.copy(p,d)
    shutil.copytree('sample',d/'sample')
    def run(action,*args,ok=True):
        r=subprocess.run([sys.executable,'review.py',action,'--sample',*args],cwd=d,capture_output=True,text=True)
        assert (r.returncode==0)==ok,r.stderr
        return r.stdout
    for i in range(4):
        s=run('next')
        card=json.loads(s.split('matching this template\n')[1].split('Source follows')[0])
        for k in ['role','supplied','conclusion','limit','test','build_evidence']:card[k]='test'
        card['claims']=[{k:1 if k=='line' else 'test' for k in card['claims'][0]}]
        card.update(goals=['ROOT'],contribution='test contribution',
                    transfer=dict(law='none',target='none',law_status='unknown',
                                  target_status='unknown',witness='none'),gaps=[])
        (d/'test.json').write_text(json.dumps(card))
        run('record','--card','test.json')
    assert json.loads(run('status'))['current_cards']==4
    p=d/'sample/fm/lean/Aleph/0.0.0.0.0.PreMark.lean'
    raw=p.read_bytes()
    p.write_bytes(raw+b'\n')
    s=json.loads(run('status'))
    assert s['stale']==3 and s['current_cards']==1
    run('record','--card','test.json',ok=False)
    p.write_bytes('import Aleph.«0.0.0.0.0.Mark»\n'.encode()+raw)
    run('status',ok=False)
    p.write_bytes(raw)
    assert json.loads(run('status'))['current_cards']==4
    print('Queue, stale descendants, stale reply rejection, cycle detection and restoration passed.')

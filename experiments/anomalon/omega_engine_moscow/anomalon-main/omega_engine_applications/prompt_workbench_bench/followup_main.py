"""Prospectively admitted holdout comparison; no extension after main outcomes."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from prepare import canonical, regular_bytes, sha, write_both, atomic_write
from hard_tasks import MAIN_SEED
from hard_study import admit_calibration, freeze, freeze_retry, analyze
from hard_evidence import verify
from evidence import pack
from run_arms import run


def execute(base, strict_sequence, repository, binary, build_receipt, env_file):
    base,strict_sequence=Path(base),Path(strict_sequence)
    if MAIN_SEED!=2026113100:raise ValueError('prospective holdout seed not installed')
    body=regular_bytes(strict_sequence);s=json.loads(body)
    if s['main_started'] or len(s['phases'])!=3 or 'No pilot met' not in s['stopping_reason']:
        raise ValueError('strict sequence must end complete without a main')
    for p in s['phases']:
        capsule=Path(p['sealed'])
        subprocess.run([sys.executable,'-B',str(capsule/'implementation-used/hard_evidence.py'),'verify',str(capsule),'--expected-manifest',p['manifest_sha256']],check=True,capture_output=True)
    choice=admit_calibration(s['phases'])
    doc=regular_bytes(Path(__file__).with_name('protocol_v7_admission.md'))
    admission=dict(rule='protocol_v7_admission.md',rule_sha256=sha(doc),rule_frozen_commit='a97819661',
                   strict_sequence_sha256=sha(body),selection=choice,
                   A_B_only=[dict(level=p['results']['level'],n=p['results']['tasks'],A=p['results']['majority_correct']['A'],B=p['results']['majority_correct']['B'],manifest_sha256=p['manifest_sha256']) for p in s['phases']],
                   excluded_from_selection=['C','costs','p-values','gap'],holdout_seed=MAIN_SEED,
                   scope='Separate exploratory comparison; strict calibration failed. No pilot observations pooled.')
    index=base/'followup.json'
    if index.exists() or (base/'main-primary').exists():raise ValueError('existing follow-up; no replacement calls')
    state=dict(admission=admission,phases=[]);atomic_write(index,canonical(state)+b'\n')
    root,mirror=base/'main-primary',base/'main-mirror'
    freeze(root,mirror,binary,repository,build_receipt,'main',choice['level'])
    write_both(root,mirror,'admission.json',canonical(admission)+b'\n')
    write_both(root,mirror,'strict-sequence.json',body)
    m=json.loads(regular_bytes(root/'manifest.json'));m.update(admission_kind='prospective_fallback',stopping='Fixed N60; original outcome rules; no extension, replacement, fallback or hidden retry.')
    m['files'].update({n:sha(regular_bytes(root/n)) for n in ['admission.json','strict-sequence.json']})
    manifest=canonical(m)+b'\n';write_both(root,mirror,'manifest.json',manifest);write_both(root,mirror,'manifest.sha256',(sha(manifest)+'\n').encode())
    print(json.dumps(dict(admission=admission,calls=540,manifest_sha256=sha(manifest))),flush=True)

    def finish(name,root,mirror):
        result=analyze(root)
        for n in ['scores.jsonl','results.json','accounting-states.jsonl']:write_both(root,mirror,n,regular_bytes(root/n))
        sealed=base/('sealed-'+name);receipt=pack(root,sealed,verifier=verify)
        state['phases'].append(dict(name=name,root=str(root),mirror=str(mirror),sealed=str(sealed),manifest_sha256=receipt['manifest_sha256'],results=result))
        atomic_write(index,canonical(state)+b'\n');print(json.dumps(dict(phase=name,results=result)),flush=True)
    run(root,mirror,binary,env_file);finish('main',root,mirror)
    # Eligibility is native rejection only, never an oracle-error selection.
    records=[json.loads(regular_bytes(p)) for p in (root/'replies').glob('*.json')]
    rejected=any(r['arm']=='C' and any(c['verdict']=='Rejected' for c in r['host_check']['checks']) for r in records)
    if rejected:
        retry,copy=base/'retry-primary',base/'retry-mirror'
        prepared=freeze_retry(root,retry,copy,binary,repository,build_receipt)
        print(json.dumps(dict(phase='retry',prepared=prepared)),flush=True)
        run(retry,copy,binary,env_file);finish('retry',retry,copy)
    state['stopping_reason']='Fixed holdout completed. Retry separately reported; no extension.'
    atomic_write(index,canonical(state)+b'\n');return state


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--base',required=True,type=Path);p.add_argument('--strict-sequence',required=True,type=Path);p.add_argument('--repository',required=True,type=Path);p.add_argument('--binary',required=True,type=Path);p.add_argument('--build-receipt',required=True,type=Path);p.add_argument('--env-file',required=True,type=Path);a=p.parse_args()
    print(json.dumps(execute(a.base,a.strict_sequence,a.repository,a.binary,a.build_receipt,a.env_file),indent=2))

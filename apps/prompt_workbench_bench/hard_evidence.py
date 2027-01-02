"""V7 capsule replay; raw-byte custody is not provider attestation."""
import argparse
import base64
import json
from pathlib import Path
from evidence import pack as shared_pack, members, controlled_read
from hard_study import analyze, admit_calibration, retry_prompts
from hard_tasks import generate, MAIN_SEED, PILOT_SEEDS
from prepare import sha, canonical, judge_hashes


def verify(root, expected_manifest=None):
    if not __debug__: raise RuntimeError('assertions must be enabled')
    root=Path(root);inventory_body=controlled_read(root,'inventory.json');inventory=json.loads(inventory_body)
    if canonical(inventory)+b'\n'!=inventory_body:raise ValueError('noncanonical inventory')
    if members(root)!=sorted(list(inventory)+['inventory.json']): raise ValueError('unlisted member')
    for name,digest in inventory.items():
        if sha(controlled_read(root,name))!=digest: raise ValueError('inventory: '+name)
    body=controlled_read(root,'manifest.json');m=json.loads(body)
    if sha(body)!=controlled_read(root,'manifest.sha256').decode().strip() or (expected_manifest and sha(body)!=expected_manifest): raise ValueError('manifest mismatch')
    if m['protocol']!='procurement-hard-v7' or m['samples']!=(1 if m['phase']=='retry' else 3): raise ValueError('protocol')
    for name,digest in m['files'].items():
        if sha(controlled_read(root,name))!=digest: raise ValueError('input drift')
    for name,digest in m['implementation'].items():
        if sha(controlled_read(root,'implementation-used/'+name))!=digest: raise ValueError('implementation drift')
    if judge_hashes(controlled_read(root,'implementation-used/score.py'))!=m['independent_judge_sha256']: raise ValueError('judge drift')
    for name,value in json.loads(controlled_read(root,'source.snapshot.json')).items():
        if Path(name).is_absolute() or '..' in Path(name).parts or sha(base64.b64decode(value['bytes_base64'],validate=True))!=value['sha256']: raise ValueError('source custody')
    tasks=[json.loads(s) for s in controlled_read(root,'tasks.jsonl').splitlines()]
    if m['phase']!='retry' and tasks!=generate(m['generator_seed'],m['n'],m['level']): raise ValueError('truth generator drift')
    prompts=[json.loads(s) for s in controlled_read(root,'prompts.jsonl').splitlines()]
    if len(prompts)!=len(tasks) or len({p['id'] for p in prompts})!=len(tasks): raise ValueError('task multiplicity')
    for t,p in zip(tasks,prompts):
        if m['phase']!='retry' and (p['id']!=t['id'] or p['run']['seed_text']!=t['seed_text'] or p['C']!=p['run']['prompts'] or p['B']['system']!=p['C']['system'] or p['A']['user']!=p['B']['user']): raise ValueError('arm preservation')
    if m['phase']=='retry':
        parents={p['id']:p for p in map(json.loads,controlled_read(root,'parents.jsonl').splitlines())}
        prior=json.loads(controlled_read(root,'parent-manifest.json'))
        if sha(controlled_read(root,'parent-manifest.json'))!=m['parent_manifest_sha256']:raise ValueError('parent manifest')
        original_tasks={t['id']:t for t in generate(prior['generator_seed'],60,prior['level'])}
        for t,p in zip(tasks,prompts):
            parent=parents[t['id']]['parent_record'];wire=base64.b64decode(parents[t['id']]['parent_wire_base64'],validate=True)
            original=original_tasks[parent['id']].copy();original['id']=t['id']
            binding=dict(system=p['run']['prompts']['system'],user=p['run']['prompts']['user'],model=prior['model'],temperature=prior['temperature'],max_tokens=prior['max_tokens'])
            if sha(canonical(binding))!=parent['request_sha256'] or parent['reply_sha256']!=sha(parent['reply'].encode()) or json.loads(wire)['choices'][0]['message']['content']!=parent['reply'] or retry_prompts({'C':p['run']['prompts']},parent)!=dict(D=p['D'],E=p['E']):raise ValueError('parent request/feedback binding')
            if original!=t or parent['arm']!='C' or sha(wire)!=parent['wire_sha256'] or p['D']['system']!=p['E']['system'] or not p['E']['user'].startswith(p['D']['user']) or parent['reply'] not in p['D']['user']:raise ValueError('retry lineage')
    if m.get('admission_kind')=='prospective_fallback':
        admission=json.loads(controlled_read(root,'admission.json'));sequence=json.loads(controlled_read(root,'strict-sequence.json'))
        expected_rule = m['implementation'].get('protocol_v7_admission.md') or m['implementation']['PROTOCOL_V7_ADMISSION.md']
        if sequence['main_started'] or sha(controlled_read(root,'strict-sequence.json'))!=admission['strict_sequence_sha256'] or admit_calibration(sequence['phases'])!=admission['selection'] or m['level']!=admission['selection']['level'] or m['generator_seed']!=2026113100 or m['n']!=60 or admission['rule_sha256']!=expected_rule:raise ValueError('prospective admission mismatch')
    records=[json.loads(s) for s in controlled_read(root,'replies.jsonl').splitlines()]
    expected={f"{t['id']}-{a}-{s}" for t in tasks for a in m['arms'] for s in range(m['samples'])}
    observed=[f"{r['id']}-{r['arm']}-{r['sample']}" for r in records]
    wires=[json.loads(s)['action'] for s in controlled_read(root,'wires.jsonl').splitlines()]
    if len(observed)!=len(expected) or set(observed)!=expected or len(wires)!=len(expected) or set(wires)!=expected: raise ValueError('missing/duplicate call')
    result=analyze(root,write=False)
    if result!=json.loads(controlled_read(root,'results.json')): raise ValueError('score replay mismatch')
    for name,digest in inventory.items():
        if sha(controlled_read(root,name))!=digest: raise ValueError('changed during replay')
    return dict(manifest_sha256=sha(body),calls=len(records),replayed=True,results=result)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('command',choices=['pack','verify']);p.add_argument('source',type=Path);p.add_argument('destination',nargs='?',type=Path);p.add_argument('--expected-manifest');a=p.parse_args()
    print(json.dumps(shared_pack(a.source,a.destination,verifier=verify) if a.command=='pack' else verify(a.source,a.expected_manifest),indent=2))

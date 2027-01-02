"""Portable synthetic-run evidence, with offline integrity and scoring replay.

Never copies environment files, binaries, caches or credential databases.
The inventory binds bytes; it is not a provider signature or a spend audit.
"""
import base64
import hashlib
import json
from pathlib import Path
import shutil
import os
from prepare import canonical, sha, regular_bytes, atomic_write
from audit_accounting import audit
from score import extraction_ok, grade, exact_mcnemar


def controlled_read(root, name):
    root, relative = Path(root), Path(name)
    if root.is_symlink() or root.is_junction() or not root.is_dir():
        raise ValueError('indirect evidence root')
    if relative.is_absolute() or '..' in relative.parts or ':' in name or chr(92) in name:
        raise ValueError('unsafe evidence member')
    current = root
    for part in relative.parts[:-1]:
        current = current/part
        if current.is_symlink() or current.is_junction() or not current.is_dir():
            raise ValueError('indirect evidence directory')
    return regular_bytes(root/relative)


def members(root):
    result = []
    def fail(error):
        raise error
    for current, directories, files in os.walk(root, onerror=fail, followlinks=False):
        for name in directories:
            p = Path(current)/name
            if p.is_symlink() or p.is_junction():
                raise ValueError('indirect retained directory')
        result.extend((Path(current)/name).relative_to(root).as_posix() for name in files)
    if len({n.lower() for n in result}) != len(result):
        raise ValueError('case-colliding members')
    return sorted(result)


def pack(source, destination):
    source, destination = Path(source), Path(destination)
    destination.mkdir(parents=True, exist_ok=False)
    names = ['tasks.jsonl', 'prompts.jsonl', 'manifest.json', 'manifest.sha256',
             'results.json', 'results.frozen.json', 'scores.jsonl',
             'source.snapshot.json', 'build.provenance.json', 'accounting-states.jsonl', 'calibration.json']
    names += [f'pricing-{i}.json' for i in range(6)]
    selected = [source/name for name in names if (source/name).is_file()]
    selected += list((source/'implementation-used').iterdir())
    for p in selected:
        if p.is_symlink():
            raise ValueError('symlink refused')
        dst = destination/p.relative_to(source)
        dst.parent.mkdir(parents=True, exist_ok=True)
        atomic_write(dst, controlled_read(source, p.relative_to(source).as_posix()))
    records, wires = [], []
    for p in sorted((source/'replies').glob('*.json')):
        record = json.loads(controlled_read(source, 'replies/'+p.name))
        action = p.stem
        wire = source/f"accounting-{record['shard']}.sqlite3.replies"/(sha(action.encode())+'.wire')
        records.append(controlled_read(source, 'replies/'+p.name).rstrip(b'\r\n')+b'\n')
        wires.append(canonical(dict(action=action, bytes_base64=base64.b64encode(controlled_read(source, wire.relative_to(source).as_posix())).decode()))+b'\n')
    (destination/'replies.jsonl').write_bytes(b''.join(records))
    (destination/'wires.jsonl').write_bytes(b''.join(wires))
    inventory = {name: sha(controlled_read(destination, name)) for name in members(destination)}
    (destination/'inventory.json').write_bytes(canonical(inventory)+b'\n')
    return verify(destination)


def verify(root, expected_manifest=None):
    if not __debug__:
        raise RuntimeError("verification requires Python assertions enabled")
    root = Path(root)
    inventory_body = controlled_read(root, 'inventory.json')
    inventory = json.loads(inventory_body)
    if canonical(inventory)+b'\n' != inventory_body or members(root) != sorted(list(inventory)+['inventory.json']):
        raise ValueError('noncanonical inventory or unlisted member')
    for name, digest in inventory.items():
        p = root/name
        if p.resolve().is_relative_to(root.resolve()) is False or p.is_symlink() or sha(controlled_read(root, name)) != digest:
            raise ValueError('inventory mismatch: '+name)
    manifest_bytes = controlled_read(root, 'manifest.json')
    assert sha(manifest_bytes) == controlled_read(root, 'manifest.sha256').decode().strip()
    if expected_manifest and sha(manifest_bytes) != expected_manifest:
        raise ValueError('untrusted manifest digest')
    manifest = json.loads(manifest_bytes)
    assert manifest['protocol']=='procurement-ab-v4' and manifest['n']==60 and manifest['samples']==3
    for name, digest in manifest['files'].items():
        assert sha(controlled_read(root, name)) == digest, name
    for name, digest in manifest['implementation'].items():
        assert sha(controlled_read(root,'implementation-used/'+name))==digest, name
    for name, source in json.loads(controlled_read(root,'source.snapshot.json')).items():
        assert not Path(name).is_absolute() and '..' not in Path(name).parts
        assert sha(base64.b64decode(source['bytes_base64'],validate=True))==source['sha256']
    tasks = {t['id']: t for t in map(json.loads, controlled_read(root,'tasks.jsonl').decode().splitlines())}
    prompts = {t['id']: t for t in map(json.loads, controlled_read(root,'prompts.jsonl').decode().splitlines())}
    wires = {w['action']: base64.b64decode(w['bytes_base64'], validate=True) for w in map(json.loads, controlled_read(root,'wires.jsonl').decode().splitlines())}
    scores, seen = [], set()
    cost = 0
    policy = 'aligned'
    for record in map(json.loads, controlled_read(root,'replies.jsonl').decode().splitlines()):
        action = f"{record['id']}-{record['arm']}-{record['sample']}"
        assert action not in seen
        seen.add(action)
        assert sha(record['reply'].encode()) == record['reply_sha256']
        assert sha(wires[action]) == record['wire_sha256']
        wire = json.loads(wires[action])
        assert wire['choices'][0]['message']['content'] == record['reply']
        assert record['accounting_state']=='CompletedSettled'
        assert record['requested_model']==record['served_model']==manifest['model']
        assert record['provider']=='openrouter'
        prompt = prompts[record['id']][record['arm']]
        binding = dict(system=prompt['system'], user=prompt['user'], model=manifest['model'], temperature=manifest['temperature'], max_tokens=manifest['max_tokens'])
        assert sha(canonical(binding)) == record['request_sha256']
        task = tasks[record['id']]
        measured = grade(task, prompts[record['id']]['run'], record['reply'], )
        if record['arm']=='B' and not extraction_ok(task, prompts[record['id']]['run']):
            measured['correct']=False
        scores.append(dict(id=record['id'], arm=record['arm'], **measured))
        cost += record['cost_usd'] or 0
    expected = {f'{i}-{a}-{s}' for i in tasks for a in ['A','B'] for s in range(3)}
    assert seen==expected==set(wires)
    assert len(tasks)==60 and len(wires)==360
    assert len(controlled_read(root,'wires.jsonl').decode().splitlines())==360
    result = {}
    stored = json.loads(controlled_read(root,'results.json'))
    for subset in ['id','ood','all']:
        ids = [i for i,t in tasks.items() if subset=='all' or t['slice']==subset]
        majority = {a:{i:sum(s['correct'] for s in scores if s['id']==i and s['arm']==a)>=2 for i in ids} for a in ['A','B']}
        a,b = (sum(majority[arm].values()) for arm in ['A','B'])
        assert (a,b)==(stored[subset]['A_correct_tasks'],stored[subset]['B_correct_tasks'])
        b_only=sum(majority['B'][i] and not majority['A'][i] for i in ids)
        a_only=sum(majority['A'][i] and not majority['B'][i] for i in ids)
        assert exact_mcnemar(b_only,a_only)==stored[subset]['exact_mcnemar_p']
        result[subset]=dict(A=a,B=b)
    assert abs(cost-stored['cost_usd_reported']) < 1e-10
    ledger=audit(root)
    assert members(root)==sorted(list(inventory)+['inventory.json'])
    for name,digest in inventory.items():
        assert sha(controlled_read(root,name))==digest
    assert controlled_read(root,'inventory.json')==inventory_body
    return dict(manifest_sha256=sha(manifest_bytes),files=len(inventory),calls=len(seen),reported_cost_usd=cost,task_majorities=result,accounting=ledger)


if __name__ == '__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('root',type=Path)
    p.add_argument('--pack-to',type=Path)
    p.add_argument('--expected-manifest')
    a=p.parse_args()
    print(json.dumps(pack(a.root,a.pack_to) if a.pack_to else verify(a.root,a.expected_manifest),indent=2))

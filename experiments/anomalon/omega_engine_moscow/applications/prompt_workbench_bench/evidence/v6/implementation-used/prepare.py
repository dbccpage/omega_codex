"""Freeze the offline v6 three-arm comparison and mirror it outside checkout."""
import ast
import base64
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
from fresh_tasks import generate_fresh, SEED


def canonical(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(',', ':')).encode()


def sha(body):
    return hashlib.sha256(body).hexdigest()


def regular_bytes(path):
    path = Path(path)
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode) or getattr(info, 'st_file_attributes', 0) & 1024:
        raise ValueError('regular file required: ' + str(path))
    return path.read_bytes()


def atomic_write(path, body):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.is_symlink() or (path.exists() and not path.is_file()):
        raise ValueError('nonregular output refused')
    temporary = path.with_name(path.name + '.tmp')
    if temporary.exists() or temporary.is_symlink():
        raise ValueError('unexpected temporary output')
    with temporary.open('xb') as handle:
        handle.write(body)
        handle.flush()
        os.fsync(handle.fileno())
    temporary.replace(path)


def write_both(root, mirror, name, body):
    relative = Path(name)
    if relative.is_absolute() or '..' in relative.parts or ':' in name or '\\' in name:
        raise ValueError('unsafe artifact name')
    for directory in [Path(root), Path(mirror)]:
        if not directory.is_dir() or directory.is_symlink() or directory.is_junction():
            raise ValueError('artifact root missing or indirect')
        parent = directory
        for component in relative.parts[:-1]:
            parent = parent/component
            if parent.exists() and (not parent.is_dir() or parent.is_symlink() or parent.is_junction()):
                raise ValueError('indirect artifact directory')
        atomic_write(directory/relative, body)


def bridge(binary, commands):
    result = subprocess.run([str(binary)], input=''.join(json.dumps(c)+'\n' for c in commands), text=True, capture_output=True, check=True, encoding='utf8')
    rows = [json.loads(line) for line in result.stdout.splitlines()]
    if len(rows) != len(commands) or any('error' in row for row in rows):
        raise ValueError('Rust bridge refused: ' + str([r for r in rows if 'error' in r]))
    return rows


def source_files(repository):
    owner = repository/'omega_engine/crates_rs/omega_prompt_workbench'
    selected = []
    def fail(error):
        raise error
    for directory in [owner/'src', owner/'catalog', owner/'tests']:
        for current, directories, files in os.walk(directory, onerror=fail, followlinks=False):
            for child in directories:
                p = Path(current)/child
                if p.is_symlink() or p.is_junction():
                    raise ValueError('indirect source directory')
            selected.extend(Path(current)/name for name in files if name.endswith(('.rs', '.json', '.txt')))
    selected += [owner/'Cargo.toml', repository/'omega_engine/crates_rs/Cargo.lock']
    native = repository/'omega_engine/crates_rs/omega_symbol_game_runtime'
    selected += [native/'src/mine.rs', native/'src/catalog.rs', native/'catalog/prompt_operads.v1.json']
    return sorted(selected)


def judge_hashes(body):
    text = body.decode()
    tree = ast.parse(text)
    return {node.name: sha(ast.get_source_segment(text, node).encode()) for node in tree.body if isinstance(node, ast.FunctionDef) and node.name in {'grade', 'strict_json'}}


def prepare(root, mirror, binary, repository, build_receipt, legacy_binary):
    root, mirror, repository = Path(root).resolve(), Path(mirror).resolve(), Path(repository).resolve()
    if root == mirror or root.is_relative_to(repository) or mirror.is_relative_to(repository):
        raise ValueError('two distinct artifact roots outside the checkout are required')
    root.mkdir(parents=True, exist_ok=False)
    mirror.mkdir(parents=True, exist_ok=False)
    build_body = regular_bytes(build_receipt)
    built = json.loads(build_body)
    if sha(regular_bytes(binary)) != built['binary_sha256']:
        raise ValueError('binary no longer matches build receipt')
    for name, digest in built['input_sha256'].items():
        if sha(regular_bytes(repository/name)) != digest:
            raise ValueError('build input changed before preparation: '+name)
    write_both(root, mirror, 'build.provenance.json', build_body)
    tasks = generate_fresh()
    rows = bridge(binary, [dict(id=t['id'], seed_text=t['seed_text']) for t in tasks])
    legacy_root = repository/'omega_engine_applications/prompt_workbench_bench/evidence/v5'
    assert sha(regular_bytes(legacy_root/'manifest.json')) == 'e28ab57d6e8df4b5348d2bd2bcea7bb112b3c92857ad38012082009867eb4d90'
    legacy_manifest = json.loads(regular_bytes(legacy_root/'manifest.json'))
    assert sha(regular_bytes(legacy_binary)) == legacy_manifest['binary_sha256']
    old_rows = bridge(legacy_binary, [dict(id=t['id'], seed_text=t['seed_text']) for t in tasks])
    judge = judge_hashes(regular_bytes(Path(__file__).with_name('score.py')))
    assert judge == judge_hashes(regular_bytes(legacy_root/'implementation-used/score.py'))
    checker_name = 'omega_engine/crates_rs/omega_prompt_workbench/src/check.rs'
    old_sources = json.loads(regular_bytes(legacy_root/'source.snapshot.json'))
    assert sha(regular_bytes(repository/checker_name)) == old_sources[checker_name]['sha256']
    prompts = []
    for task, row, old in zip(tasks, rows, old_rows):
        run = row['run']
        assert run['task_id'] == old['run']['task_id'] and run['input_digest'] == old['run']['input_digest']
        assert run['family'] == old['run']['family'] and run['unresolved'] == old['run']['unresolved']
        assert 'Always include U5' in row['contract_rules']
        baseline = 'Return one JSON object in the response contract, using only supplied facts. Compute every quoted subtotal and flag, preserve unknowns, and follow the procurement contract rules below.\n'
        system = baseline + old['baseline_fields'] + old['contract_rules']
        prompts.append(dict(id=task['id'], A=dict(system=system, user=f"task_id: {run['task_id']}\ninput_digest: {run['input_digest']}\n{task['seed_text']}"), B=old['run']['prompts'], C=run['prompts'], run=run, legacy_run=old['run']))
    for name, values in [('tasks.jsonl', tasks), ('prompts.jsonl', prompts)]:
        write_both(root, mirror, name, b''.join(canonical(row)+b'\n' for row in values))
    snapshot = {}
    for path in source_files(repository):
        body = regular_bytes(path)
        snapshot[path.relative_to(repository).as_posix()] = dict(sha256=sha(body), bytes_base64=base64.b64encode(body).decode())
    changed = subprocess.check_output(['git', 'diff', '--name-only', built['source_commit'], '--', 'omega_engine/crates_rs'], cwd=repository, text=True).splitlines()
    for name in changed:
        body = regular_bytes(repository/name)
        snapshot[name] = dict(sha256=sha(body), bytes_base64=base64.b64encode(body).decode())
    write_both(root, mirror, 'source.snapshot.json', canonical(snapshot)+b'\n')
    external = Path.home()/'source/repos/proposal_fidelity_protocol_pfp'
    external_hashes = {}
    for name in ['pfp/infrastructure/workflow_accounting.py', 'pfp/infrastructure/estimated_gateway.py', 'ops/adversary/infrastructure/providers/gateway.py', 'ops/adversary/use_cases/providers/completion.py', 'ops/adversary/infrastructure/providers/budget_ledger.py']:
        body = regular_bytes(external/name)
        external_hashes[name] = sha(body)
        snapshot['external_pfp/'+name] = dict(sha256=sha(body), bytes_base64=base64.b64encode(body).decode())
    write_both(root, mirror, 'source.snapshot.json', canonical(snapshot)+b'\n')
    scripts = Path(__file__).resolve().parent
    implementation = {}
    for path in sorted(scripts.iterdir()):
        if path.suffix == '.py' or path.name in {'PROTOCOL.md', 'PROTOCOL_V5.md', 'PROTOCOL_V6.md'}:
            body = regular_bytes(path)
            write_both(root, mirror, 'implementation-used/'+path.name, body)
            implementation[path.name] = sha(body)
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=repository, text=True).strip()
    for name, digest in built['input_sha256'].items():
        if sha(regular_bytes(repository/name)) != digest:
            raise ValueError('build input changed during preparation: '+name)
    assert sha(regular_bytes(legacy_binary)) == legacy_manifest['binary_sha256']
    manifest = dict(protocol='procurement-format-v6', protocol_document='PROTOCOL_V6.md', arms=['A','B','C'], n=60, samples=3, temperature=.7, top_p=1, max_tokens=1600, reasoning='disabled', model='deepseek/deepseek-v4.1-flash', generator_seed=SEED,
                    files={name: sha(regular_bytes(root/name)) for name in ['tasks.jsonl', 'prompts.jsonl', 'source.snapshot.json', 'build.provenance.json']},
                    implementation=implementation, external_provider_sha256=external_hashes, binary_sha256=sha(regular_bytes(binary)), legacy_binary_sha256=legacy_manifest['binary_sha256'], legacy_manifest_sha256=sha(regular_bytes(legacy_root/'manifest.json')), independent_judge_sha256=judge, checker_v5_source_sha256=old_sources[checker_name]['sha256'], source_commit=built['source_commit'], checkout_commit_at_prepare=commit, owner_migration_pr='https://github.com/dbccpage/anomalon/pull/1520', dispatch_shuffle_seed=SEED,
                    budget=dict(shard_calls=60, shard_estimated_microusd=50000, max_shards=9, prior_interrupted_run_reserved_microusd=300000),
                    stopping='Fixed N=60; no extension, fallbacks, repair turns or automatic retries.',
                    scope='Fresh matched formatting experiment. A plain, B exact v5 Workbench, C revised Workbench. Primary: tasks with all three strict-object-clean samples, paired C versus B. Unchanged independent factual judge; accuracy guard and A comparisons secondary. No decoder schema enforcement or output repair. v4/v5 immutable.')
    body = canonical(manifest)+b'\n'
    write_both(root, mirror, 'manifest.json', body)
    write_both(root, mirror, 'manifest.sha256', (sha(body)+'\n').encode())
    return manifest


if __name__ == '__main__':
    import argparse
    p = argparse.ArgumentParser()
    p.add_argument('root', type=Path); p.add_argument('--mirror', required=True, type=Path); p.add_argument('--binary', required=True, type=Path); p.add_argument('--repository', required=True, type=Path); p.add_argument('--build-receipt', required=True, type=Path); p.add_argument('--legacy-binary', required=True, type=Path)
    a = p.parse_args()
    m = prepare(a.root, a.mirror, a.binary, a.repository, a.build_receipt, a.legacy_binary)
    print(json.dumps(dict(protocol=m['protocol'], source_commit=m['source_commit'], tasks=m['n'], provider_calls=0)))

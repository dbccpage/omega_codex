"""Bounded OpenRouter comparison; durable intent before send, no hidden retry."""
import argparse
import json
import os
from pathlib import Path
import random
import sqlite3
import sys
from prepare import atomic_write, bridge, canonical, regular_bytes, sha, write_both


def validate_frozen(root, binary, legacy_binary=None):
    root = Path(root)
    body = regular_bytes(root/'manifest.json')
    if sha(body) != regular_bytes(root/'manifest.sha256').decode().strip():
        raise ValueError('manifest drift')
    manifest = json.loads(body)
    if manifest['protocol'] not in ['procurement-format-v6', 'procurement-hard-v7']:
        raise ValueError('runner requires a separately frozen v6 or v7 protocol')
    if manifest['protocol']=='procurement-hard-v7' and (not 1<=manifest['max_tokens']<=3000 or not 1<=manifest['budget']['shard_calls']<=64 or not 0<manifest['budget']['shard_estimated_microusd']<=50000):
        raise ValueError('accounted gateway token/call/allowance limits exceeded')
    for name, digest in manifest['files'].items():
        if sha(regular_bytes(root/name)) != digest:
            raise ValueError('input drift: '+name)
    for name, digest in manifest['implementation'].items():
        if sha(regular_bytes(Path(__file__).with_name(name))) != digest:
            raise ValueError('implementation drift: '+name)
    if sha(regular_bytes(binary)) != manifest['binary_sha256']:
        raise ValueError('binary drift')
    if manifest['protocol']=='procurement-format-v6' and sha(regular_bytes(legacy_binary)) != manifest['legacy_binary_sha256']:
        raise ValueError('legacy binary drift')
    external = Path.home()/'source/repos/proposal_fidelity_protocol_pfp'
    for name, digest in manifest.get('external_provider_sha256', {}).items():
        if sha(regular_bytes(external/name)) != digest:
            raise ValueError('provider adapter drift: '+name)
    return manifest, body


def pending_allowed(root, mirror, action, binding):
    present = []
    for directory in [Path(root), Path(mirror)]:
        receipt = directory/'replies'/f'{action}.json'
        present.append(receipt.exists())
        if receipt.exists():
            record = json.loads(regular_bytes(receipt))
            if record['request_sha256'] != binding or sha(record['reply'].encode()) != record['reply_sha256']:
                raise ValueError('cached reply drift')
        elif (directory/'intents'/f'{action}.json').exists():
            raise ValueError('unreceipted intent; outcome unknown; no automatic retry: '+action)
    if any(present) and not all(present):
        raise ValueError('receipt copies disagree; restore and verify before dispatch')
    return not any(present)


def mirror_ledger(root, mirror, shard):
    source = (Path(root)/f'accounting-{shard}.sqlite3').resolve()
    destination = Path(mirror)/source.name
    regular_bytes(source)
    if destination.is_symlink() or (destination.exists() and not destination.is_file()):
        raise ValueError('indirect ledger output')
    with sqlite3.connect('file:'+source.as_posix()+'?mode=ro', uri=True) as connection:
        with sqlite3.connect(destination) as backup:
            connection.backup(backup)


def run(root, mirror, binary, env_file, legacy_binary=None):
    root, mirror = Path(root), Path(mirror)
    manifest, body = validate_frozen(root, binary, legacy_binary)
    if regular_bytes(mirror/'manifest.json') != body:
        raise ValueError('mirror manifest mismatch')
    external = Path.home()/'source/repos/proposal_fidelity_protocol_pfp'
    sys.path.insert(0, str(external))
    os.environ['CORE_CREDENTIAL_DISCOVERY'] = 'off'
    os.environ['PFP_REASONING'] = 'off'
    from pfp.infrastructure.workflow_accounting import create_accounted_openrouter_gateway
    from adversary.domain.providers.types import CandidateRequest, DecodingParamsV1, Provider
    from operations.domain.rop.result import Err
    prompts = {p['id']: p for p in map(json.loads, regular_bytes(root/'prompts.jsonl').decode().splitlines())}
    schedule = [(id, arm, sample) for id in prompts for sample in range(manifest['samples']) for arm in manifest['arms'] if arm in prompts[id]]
    random.Random(manifest['dispatch_shuffle_seed']).shuffle(schedule)
    completed = 0
    for shard in range(manifest['budget']['max_shards']):
        validate_frozen(root, binary, legacy_binary)
        shard_calls=manifest['budget'].get('shard_calls',60)
        items = schedule[shard*shard_calls:(shard+1)*shard_calls]
        model, tokens = manifest['model'], manifest['max_tokens']
        pending = []
        for id, arm, sample in items:
            prompt = prompts[id][arm]
            action = f'{id}-{arm}-{sample}'
            binding = sha(canonical(dict(system=prompt['system'], user=prompt['user'], model=model, temperature=.7, max_tokens=tokens)))
            if not pending_allowed(root, mirror, action, binding):
                completed += 1
                continue
            request = CandidateRequest(prompt['system'], prompt['user'], decoding=DecodingParamsV1(temperature=.7, top_p=1., allow_fallbacks=False, require_parameters=True, thinking='disabled'))
            pending.append((action, request, binding, id, arm, sample))
        ledger = root/f'accounting-{shard}.sqlite3'
        if len(pending) < len(items) and not ledger.exists():
            raise ValueError('cached replies without their ledger; refuse a new allowance')
        gateway = create_accounted_openrouter_gateway(model, tokens, env_file=env_file, max_estimated_cost_microusd=manifest['budget']['shard_estimated_microusd'], max_calls=len(items), accounting_path=ledger, run_id=f"{'format-v6' if manifest['protocol']=='procurement-format-v6' else manifest['protocol']}:{sha(body)}:{shard}", objective_sha256=sha(body), timeout=90)
        price = root/f'pricing-{shard}.json'
        if not price.exists():
            write_both(root, mirror, price.name, canonical(gateway.price)+b'\n')
        for at in range(0, len(pending), 4):
            if any((directory/'STOP_AFTER_BATCH').exists() for directory in [root,mirror]):
                raise RuntimeError('cooperative stop before dispatch; all preceding batches retained; do not retry unknown actions')
            batch = pending[at:at+4]
            for action, request, binding, id, arm, sample in batch:
                write_both(root, mirror, f'intents/{action}.json', canonical(dict(action=action, shard=shard, request_sha256=binding, state='dispatch_may_occur_no_automatic_retry'))+b'\n')
            outcome = gateway.complete_batch_result({action: request for action, request, *_ in batch}, provider=Provider.OPENROUTER, model=model)
            if isinstance(outcome, Err):
                raise RuntimeError('batch refused; inspect retained intents and ledger before any further action: '+outcome.error.code)
            stopped = False
            for action, request, binding, id, arm, sample in batch:
                result = outcome.value[action]['outcome']
                if isinstance(result, Err):
                    write_both(root, mirror, f'failures/{action}.json', canonical(dict(code=result.error.code, request_sha256=binding, state='unknown_or_refused_no_retry'))+b'\n')
                    stopped = True
                    continue
                value = result.value
                candidate = value.candidate
                wire = json.loads(value.reply_bytes)
                report = bridge(binary, [dict(command='check', run=prompts[id]['run'], reply=candidate.content)])[0]
                record = dict(id=id, arm=arm, sample=sample, shard=shard, request_sha256=binding, reply=candidate.content, reply_sha256=sha(candidate.content.encode()), wire_sha256=sha(value.reply_bytes), requested_model=model, served_model=candidate.model, provider=candidate.provider, transport=candidate.transport, cost_usd=candidate.cost_usd, input_tokens=candidate.input_tokens, output_tokens=candidate.output_tokens, finish_reason=wire.get('choices', [{}])[0].get('finish_reason'), accounting_state=value.state, host_check=report)
                name = f'accounting-{shard}.sqlite3.replies/{sha(action.encode())}.wire'
                if regular_bytes(root/name) != value.reply_bytes:
                    raise ValueError('gateway wire mismatch')
                write_both(root, mirror, name, value.reply_bytes)
                write_both(root, mirror, f'replies/{action}.json', canonical(record)+b'\n')
                completed += 1
                if value.state != 'CompletedSettled' or candidate.model != model or candidate.provider != 'openrouter':
                    stopped = True
            mirror_ledger(root, mirror, shard)
            print(json.dumps(dict(completed=completed, total=len(schedule), shard=shard)), flush=True)
            if stopped:
                raise RuntimeError('accounting/model identity stop; no automatic retry')


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('root', type=Path); p.add_argument('--mirror', required=True, type=Path); p.add_argument('--binary', required=True, type=Path); p.add_argument('--env-file', required=True, type=Path); p.add_argument('--legacy-binary', type=Path)
    a = p.parse_args()
    run(a.root, a.mirror, a.binary, a.env_file, a.legacy_binary)

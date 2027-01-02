#!/usr/bin/env python3
"""Dispatch SGW-001..008 to OpenRouter and save Moscow-style evidence."""
import hashlib, json, os, time, urllib.request
from datetime import datetime, timezone
from pathlib import Path

MODEL = 'tencent/hy4.1-flash'
MAX_OUTPUT_TOKENS = 32_000  # OpenRouter maximum, used for every model call.
URL = 'https://openrouter.ai/api/v1/chat/completions'
HERE = Path(__file__).resolve().parent
PLAN = json.loads((HERE / 'plan_50_step_symbolgame_walk.json').read_text(encoding='utf-8'))


def request(messages):
    payload = {'model': MODEL, 'messages': messages,
               'max_tokens': MAX_OUTPUT_TOKENS, 'temperature': 0}
    req = urllib.request.Request(URL, data=json.dumps(payload).encode(), headers={
        'Authorization': 'Bearer ' + os.environ['OPENROUTER_API_KEY'],
        'Content-Type': 'application/json', 'X-Title': 'Symbol Game Research Walk'})
    start = time.time()
    with urllib.request.urlopen(req, timeout=600) as response:
        data = json.load(response)
    choice = data['choices'][0]
    content = choice.get('message', {}).get('content') or ''
    usage = data.get('usage', {})
    return content, {'model_requested': MODEL, 'model_served': data.get('model'),
        'finish_reason': choice.get('finish_reason'), 'reasoning_tokens': (usage.get('completion_tokens_details') or {}).get('reasoning_tokens'),
        'provider': data.get('provider'),
        'prompt_tokens': usage.get('prompt_tokens'), 'completion_tokens': usage.get('completion_tokens'),
        'total_tokens': usage.get('total_tokens'), 'cost_usd': usage.get('cost'),
        'latency_s': round(time.time()-start, 3)}


def yaml_block(value):
    return '|2-\n' + ''.join('  '+line+'\n' for line in value.splitlines())


def run(step):
    n = int(step['step_id'][-3:])
    prompt = f'''SYSTEM
You are the proposing model in an exact, source-grounded Symbol Game research walk. Return a detailed, challengeable response for this one step. Separate proposed results from executed checks. Do not invent tool runs, fixtures, receipts, or source facts. Analyze the controls explicitly and state what evidence would adjudicate each.

USER
Step {step['step_id']} of 50. Generation {step['generation']}.
Objective: {step['objective']}
Frozen independent evaluator contract: {step['frozen_evaluator']['method']}
Positive control: {step['positive_control']}
Negative control: {step['negative_control']}
Planned stop condition: {step['budget_and_stop_condition']['stop']}

Return these sections: Result, Exact contract, Positive control, Negative control, Falsifiers, Unresolved obligations, Next step. Be precise about rational data, parser semantics, graph orientation, and what the independent evaluator must recompute. A control is NOT EXECUTED unless you actually execute a computation shown entirely in this prompt. Do not claim the repository fixture has been loaded.'''
    prompt_hash = hashlib.sha256(prompt.encode()).hexdigest()
    messages = [{'role': 'user', 'content': prompt}]
    content = ''
    calls = []
    usage = {}
    for continuation in range(17):
        part, meta = request(messages)
        meta['continuation'] = continuation
        calls.append(meta)
        usage = meta
        if part.strip():
            content += ('\n' if content else '') + part
        if meta['finish_reason'] != 'length' and content.strip():
            break
        messages.append({'role': 'assistant', 'content': part if part else '[The previous completion budget was consumed by reasoning before visible answer text.]'})
        messages.append({'role': 'user', 'content': f'Continue SGW-{n:03} from the complete conversation context. Give the requested substantive answer now. If you have not yet answered the objective, do so before adding more reasoning. Preserve all exact details, controls, and uncertainty labels. This request has the full maximum output budget.'})
    if not content.strip():
        raise RuntimeError(f'SGW-{n:03} exhausted 17 maximum-token continuations with no visible answer')
    usage = {'model_requested': MODEL, 'model_served': calls[-1].get('model_served'),
             'provider': calls[-1].get('provider'), 'finish_reason': calls[-1].get('finish_reason'),
             'prompt_tokens': sum(x.get('prompt_tokens') or 0 for x in calls),
             'completion_tokens': sum(x.get('completion_tokens') or 0 for x in calls),
             'total_tokens': sum(x.get('total_tokens') or 0 for x in calls),
             'cost_usd': sum(x.get('cost_usd') or 0 for x in calls), 'calls': calls}
    response_hash = hashlib.sha256(content.encode()).hexdigest()
    (HERE/'prompts').mkdir(exist_ok=True); (HERE/'responses').mkdir(exist_ok=True); (HERE/'records').mkdir(exist_ok=True)
    (HERE/f'prompts/sgw_prompt_{n:03}.yaml').write_text(
        f'sha256: {prompt_hash}\nstep: "{step["step_id"]}"\nsources: []\nprompt: '+yaml_block(prompt), encoding='utf-8')
    response_yaml = (f'sha256: {response_hash}\nprompt_sha256: "{prompt_hash}"\n'
        f'prompt_file: "sgw_prompt_{n:03}.yaml"\nstep: "{step["step_id"]}"\nrole: "proposer"\n'
        f'source: "OpenRouter {MODEL}"\nfinish: "{usage["finish_reason"]}"\nchecks: {{"independent_evaluator": "not_run"}}\nresponse: '+yaml_block(content))
    (HERE/f'responses/sgw_response_{n:03}.yaml').write_text(response_yaml, encoding='utf-8')
    (HERE/f'responses/sgw_response_{n:03}.md').write_text(
        f'# {step["step_id"]} · OpenRouter proposal\n\nModel `{MODEL}` · finish `{usage["finish_reason"]}` · `{usage["total_tokens"]}` tokens · cost `${usage["cost_usd"]}`.\n\nIndependent controls were not run by the model dispatch.\n\n{content}\n', encoding='utf-8')
    record = {'step': step['step_id'], 'status': 'answered', 'prompt_sha256': prompt_hash,
        'response_sha256': response_hash, 'model': MODEL, 'usage': usage,
        'control_status': 'not_run', 'recorded_at_utc': datetime.now(timezone.utc).isoformat()}
    (HERE/f'records/sgw_{n:03}_record.json').write_text(json.dumps(record, indent=2)+'\n', encoding='utf-8')
    return usage


if __name__ == '__main__':
    total = 0.0
    for step in PLAN['steps'][:8]:
        usage = run(step)
        total += usage.get('cost_usd') or 0.0
        print(json.dumps({'step': step['step_id'], 'tokens': usage['total_tokens'],
                          'cost_usd': usage['cost_usd']}), flush=True)
    print(json.dumps({'status': 'SGW-001..008 completed', 'cost_usd': total}), flush=True)

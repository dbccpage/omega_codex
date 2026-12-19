"""NVIDIA research runner.

PowerShell examples:
    python kimi.py KIMI-PRO
    python kimi.py KIMI-PRO 1 3 5
    python kimi.py KIMI-PRO --list
    python kimi.py KIMI-PRO 1 --dry-run
    python kimi.py KIMI-PRO --reset

Dependencies: pip install requests python-dotenv
Credentials: NVIDIA_API_KEY in repository .env (or .ENV).
    python kimi.py  # defaults to KIMI-PRO
Default input and output are relative to this script.
Each prompt is an independent API request.
"""
import argparse
import json
import os
import re
import sys
import time
from pathlib import Path

DEFAULT_MODEL = "KIMI-PRO"

# Enable additional models by adding their verified NVIDIA model IDs and
# provider-specific request parameters here. CLI choices update automatically.
MODELS = {
    "KIMI-PRO": {
        "id": "moonshotai/kimi-k3.1-pro",
        "max_tokens": 65536,
        "parameters": {"reasoning_effort": "max", "seed": 0},
    },
    # "NEMOTRON": {"id": "<NVIDIA model ID>", "max_tokens": ..., "parameters": {}},
    # "DEEPSEEK": {"id": "<NVIDIA model ID>", "max_tokens": ..., "parameters": {}},
}
HERE = Path(__file__).resolve().parent
URL = 'https://integrate.api.nvidia.com/v1/chat/completions'


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('model', nargs='?', default=DEFAULT_MODEL, type=str.upper, choices=MODELS)
    p.add_argument('picks', nargs='*', type=int)
    p.add_argument('-i', '--input', type=Path, default=HERE / 'prompts.md')
    p.add_argument('-o', '--output', type=Path, default=HERE / 'kimi_output.md')
    p.add_argument('-l', '--list', action='store_true')
    p.add_argument('-d', '--dry-run', action='store_true')
    p.add_argument('--reset', action='store_true')
    p.add_argument('--timeout', type=int, default=3600)
    p.add_argument('--max-output-tokens', type=int, default=None)
    a = p.parse_args()
    config = MODELS[a.model]
    MODEL = config["id"]
    cap = config["max_tokens"]
    if a.max_output_tokens is None:
        a.max_output_tokens = cap
    if a.timeout <= 0 or not 0 < a.max_output_tokens <= cap:
        p.error(f'Invalid timeout or token budget (1–{cap})')
    src = a.input.read_text(encoding='utf-8-sig')
    section = re.search(r'^##[ \t]+(?:Prompts|Execute These Queries)[ \t]*\n(.*?)(?=^#{1,2}[ \t]|\Z)', src, re.M | re.S | re.I)
    if not section:
        p.error('Missing ## Prompts or ## EXECUTE THESE QUERIES')
    prompts = [(t.strip(), re.sub(r'(?:\n[ \t]*---[ \t]*)+\s*$', '', b.strip()).strip()) for t,b in re.findall(r'^###[ \t]+([^\n]+)\n(.*?)(?=^###[ \t]|\Z)', section.group(1), re.M | re.S)]
    prompts = [(t,b) for t,b in prompts if b]
    if not prompts:
        p.error('No prompts found')
    picks = a.picks or list(range(1, len(prompts)+1))
    if any(i < 1 or i > len(prompts) for i in picks):
        p.error(f'Prompt index must be 1–{len(prompts)}')
    def payload(body):
        return dict(model=MODEL, messages=[dict(role='user', content=body)], max_tokens=a.max_output_tokens, stream=True, **config['parameters'])
    if a.list:
        for i,(t,b) in enumerate(prompts,1): print(f'{i:3}. {t} [{len(b):,} chars]')
        return 0
    if a.dry_run:
        for i in picks: print(json.dumps(payload(prompts[i-1][1]), ensure_ascii=False, indent=2))
        return 0
    import requests
    from dotenv import load_dotenv
    for root in (HERE, *HERE.parents):
        env = next((root / name for name in ('.env', '.ENV') if (root / name).is_file()), None)
        if env is not None:
            load_dotenv(env)
            break
    key = os.getenv('NVIDIA_API_KEY')
    if not key: p.error('Set NVIDIA_API_KEY in .env or the environment')
    headers = {'Authorization': f'Bearer {key}', 'Accept': 'text/event-stream'}
    a.output.parent.mkdir(parents=True, exist_ok=True)
    if a.reset or not a.output.exists(): a.output.write_text('# Kimi Research Responses\n', encoding='utf-8')
    failures = 0
    for i in picks:
        title, body = prompts[i-1]
        start = time.monotonic()
        print(f'\n[{i}/{len(prompts)}] {MODEL} — {title}', flush=True)
        with a.output.open('a', encoding='utf-8') as f:
            f.write(f'\n\n## {title}\n\n- Model: `{MODEL}`\n- Request parameters: {json.dumps(config["parameters"])}\n- Max tokens: {a.max_output_tokens}\n\n### Input\n\n{body}\n\n### Response\n\n'); f.flush()
            finish = None; usage = None; response_id = None; done = False
            try:
                with requests.post(URL, headers=headers, json=payload(body), stream=True, timeout=(30,a.timeout)) as r:
                    r.raise_for_status()
                    r.encoding = 'utf-8'
                    for line in r.iter_lines(decode_unicode=True):
                        if not line or not line.startswith('data:'): continue
                        data = line[5:].strip()
                        if data == '[DONE]': done = True; break
                        event = json.loads(data)
                        if event.get('error'): raise RuntimeError(str(event['error']))
                        response_id = event.get('id') or response_id
                        usage = event.get('usage') or usage
                        for choice in event.get('choices', []):
                            delta = choice.get('delta') or {}
                            reasoning = delta.get('reasoning_content') or delta.get('reasoning')
                            if isinstance(reasoning,str): print(reasoning, end='', file=sys.stderr, flush=True)
                            content = delta.get('content')
                            if isinstance(content,str):
                                print(content,end='',flush=True); f.write(content); f.flush()
                            finish = choice.get('finish_reason') or finish
                if finish != 'stop':
                    failures += 1
                f.write(f'\n\n### Receipt\n\n- Response ID: {response_id}\n- Finish reason: {finish}\n- SSE done: {done}\n- Duration: {time.monotonic()-start:.1f}s\n- Usage: {json.dumps(usage)}\n')
            except KeyboardInterrupt:
                f.write('\n\n**INTERRUPTED**\n'); return 130
            except Exception as exc:
                failures += 1
                print(f'\nERROR: {exc}', file=sys.stderr)
                f.write(f'\n\n**FAILED:** {exc}\n')
    print(f'\nCompleted: {len(picks)-failures}/{len(picks)} | Output: {a.output.resolve()}')
    return int(bool(failures))


if __name__ == '__main__':
    sys.exit(main())

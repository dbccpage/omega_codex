"""One-shot Regge screen. Run each stage once in order with OPENROUTER_API_KEY."""
import hashlib
import json
import os
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from urllib.request import Request, urlopen
from urllib.error import HTTPError
from pathlib import Path

CODE = Path(__file__).resolve().parent

from .walk2 import prompt, rational, reference, score

ROOT = Path("screen")
LEVELS = ("full", "compact", "glyph")
MODEL = "deepseek/deepseek-v4.1-flash-1214"
SETTINGS = dict(model=MODEL, temperature=0.3, max_tokens=32000,
                reasoning=dict(effort="high", exclude=True),
                provider=dict(only=["baidu"], allow_fallbacks=False,
                              max_price=dict(prompt=0.03, completion=0.10, request=0)))


def inscription(level, j):
    if level == "short":
        return (f"j={j};x=0…2j;Wₓ={{j j x;j j j}}₆ⱼ;Tₓ=(−1)^(3j+x)(2x+1)Wₓ³\n"
                "JSON only [[W₀,…,W₂ⱼ],[T₀,…,T₂ⱼ],Wⱼ²,ΣTₓ] quoted fractions")
    return prompt(level, j)


def checks(reply, j):
    gold = reference(j)
    try:
        data = json.loads(reply)
    except (ValueError, RecursionError):
        data = None

    def matches(s, q):
        try:
            return rational(s) == q
        except ValueError:
            return False

    fields = data if isinstance(data, list) and len(data) == 4 else [None]*4
    rows = {}
    for name, row, expected in zip(("W", "T"), fields, gold):
        row = row if isinstance(row, list) else []
        rows[name] = [i < len(row) and matches(row[i], q) for i, q in enumerate(expected)]
        rows[name + "_length_ok"] = len(row) == len(expected)
    return dict(status=score(reply, j), **rows,
                left=matches(fields[2], gold[2]), right=matches(fields[3], gold[3]))


def call(job):
    level, j, trial = job
    path = ROOT / f"{level}-{j}-{trial}.json"
    message = inscription(level, j)
    payload = dict(SETTINGS, messages=[dict(role="user", content=message)])
    record = dict(level=level, spin=j, trial=trial, request=payload,
                  characters=len(message), system_tokens=0, dictionary_tokens=0)
    with path.open("x") as file:
        json.dump(record, file)
    req = Request("https://openrouter.ai/api/v1/chat/completions",
                  json.dumps(payload).encode(),
                  {"Authorization": "Bearer " + os.environ["OPENROUTER_API_KEY"],
                   "Content-Type": "application/json"})
    start = time.monotonic()
    try:
        try:
            response = urlopen(req, timeout=600)
        except HTTPError as exc:
            response = exc
        with response:
            raw = response.read().decode()
        record.update(seconds=round(time.monotonic()-start, 3), http=response.status)
        if response.status != 200:
            record["error"] = json.loads(raw)["error"]["message"][:200]
        else:
            body = json.loads(raw)
            choice = body["choices"][0]
            usage = body["usage"]
            reply = choice["message"]["content"] or ""
            record.update(provider=body["provider"], model=body["model"], id=body["id"],
                          usage=usage, user_with_framing_tokens=usage["prompt_tokens"],
                          finish=choice["finish_reason"], raw_response=reply,
                          checks=checks(reply, j))
    except Exception as exc:
        record["error"] = type(exc).__name__
    finally:
        text = json.dumps(record, indent=2, ensure_ascii=False)
        if os.environ["OPENROUTER_API_KEY"] in text:
            raise RuntimeError("reflected credential")
        path.write_text(text + "\n", encoding="utf-8")
    print(path, record.get("error"), record.get("checks", {}).get("status"),
          record.get("usage", {}).get("cost"), flush=True)


def passed(level):
    for trial in range(1, 4):
        r = json.loads((ROOT / f"{level}-2-{trial}.json").read_text(encoding="utf-8"))
        if (r.get("level") != level or r.get("spin") != 2 or r.get("trial") != trial
                or r.get("request") != dict(SETTINGS, messages=[dict(role="user", content=inscription(level, 2))])
                or r.get("finish") != "stop" or score(r.get("raw_response", ""), 2) != "pass"):
            return False
    return True


def main(stage):
    for name, digest in {
        "PonzanoRegge.py": "f536c71b46e13005216674a9010c088d51ac0ac7edeb48be8aabda9b1fa2f369",
        "walk2.py": "39cf545663a5a35dfce2b4edeb8b68e76ba83b6c557f6a65f644cd9286dc44c1",
    }.items():
        if hashlib.sha256((CODE / name).read_bytes()).hexdigest() != digest:
            raise SystemExit("baseline changed")
    if not os.getenv("OPENROUTER_API_KEY"):
        raise SystemExit("missing key")
    ROOT.mkdir(exist_ok=True)
    if stage == "initial":
        jobs = [(level, 2, n) for n in range(1, 4) for level in LEVELS]
    elif stage == "rewrite" and any(map(passed, LEVELS)):
        jobs = [("short", 2, n) for n in range(1, 4)]
    elif stage == "holdout":
        jobs = [(level, j, 1) for j in (3, 4) for level in (*LEVELS, "short")
                if passed(level)]
    else:
        raise SystemExit("no eligible stage")
    # Reserve $0.004 even on failure. 32k output and 1k input at caps cost $0.00323.
    if len(list(ROOT.glob("*.json"))) + len(jobs) > 20:
        raise SystemExit("budget")
    if any(len(inscription(level, j).encode()) > 900 for level, j, _ in jobs):
        raise SystemExit("prompt too long")
    (ROOT / stage).touch(exist_ok=False)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(call, jobs))


if __name__ == "__main__":
    main(sys.argv[1])

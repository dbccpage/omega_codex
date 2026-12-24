#!/usr/bin/env python3
"""omega_engine_v0.py: staged multi-model round engine for experiment 008.

AuthorityEffect: None. The engine moves text between models and a host harness.
No model reply is a verdict: only host checks (crucible_test.py and the state
validator below) decide what a round receipt says.

One round (written to ../round_NNN/):
    1 constructor   writes candidates (no antibodies in its prompt)
    2 host          extracts candidates, runs crucible_test.py on each
    3 opposer       one call per candidate, with the harness receipt inlined
    4 consolidator  writes the next round's state (YAML); the host validates it,
                    allows two repair turns that carry host error text only

Usage:
    python omega_engine_v0.py run [--state PATH] [--rounds N] [--dry-run] [--allow-paid]
    python omega_engine_v0.py roster
Keys are read from the repo .env (or .ENV) and never printed.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import re
import ssl
import sys
import time
import urllib.error
import urllib.request
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path

import yaml

CODE = Path(__file__).resolve().parent
ROOT = CODE.parent
TEMPLATES = CODE / "templates"
HARNESS_PATH = ROOT / "round_005" / "crucible_test.py"
SEED_STATE = CODE / "seed_state.yaml"
ROSTER_PATH = CODE / "roster.yaml"

PROVIDERS = {
    "openrouter": ("https://openrouter.ai/api/v1", "OPENROUTER_API_KEY"),
    "nvidia": ("https://integrate.api.nvidia.com/v1", "NVIDIA_API_KEY"),
    "gemini": ("https://generativelanguage.googleapis.com/v1beta/openai", "GEMINI_API_KEY"),
    "cohere": ("https://api.cohere.ai/compatibility/v1", "COHERE_API_KEY"),
}
MAX_ACTIVE_ANTIBODIES = 5
MAX_REPAIR_TURNS = 2
CONSTRUCTOR_CLIP = 40000
CRITIC_CLIP = 20000
STATE_KEYS = ("round", "crucible", "mutagens", "taboos", "dead_ends", "operons",
              "antibodies", "decisions", "harness_change_request", "notes")
OPERON_STATUS = {"harness_checked", "critic_witnessed", "conjecture"}
DECISION_ACTIONS = {"add", "rewrite", "remove", "lift", "reactivate"}


class Refusal(Exception):
    def __init__(self, code: str, detail: str = ""):
        super().__init__(f"{code}: {detail}")
        self.code, self.detail = code, detail


@dataclass(frozen=True)
class Model:
    key: str
    provider: str
    model: str
    cost: str
    max_tokens: int
    temperature: float
    extra: dict


@dataclass
class Reply:
    text: str
    model_key: str
    usage: dict = field(default_factory=dict)
    finish: str = ""
    errors: list = field(default_factory=list)


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def put(path: Path, text: str) -> str:
    data = text.encode("utf-8")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return sha256(data)


def repo_root() -> Path:
    for p in [CODE, *CODE.parents]:
        if (p / ".git").exists():
            return p
    raise Refusal("NO_REPO_ROOT")


def load_env() -> dict:
    env: dict[str, str] = {}
    for name in (".env", ".ENV"):
        path = repo_root() / name
        if path.is_file():
            for raw in path.read_text(encoding="utf-8", errors="replace").splitlines():
                line = raw.strip()
                if line and not line.startswith("#") and "=" in line:
                    k, v = line.split("=", 1)
                    env.setdefault(k.strip(), v.strip().strip('"').strip("'"))
    return env


def load_roster(path: Path = ROSTER_PATH) -> tuple[dict, dict]:
    data = yaml.safe_load(path.read_text(encoding="utf-8"))
    models = {k: Model(k, v["provider"], v["model"], v["cost"], int(v["max_tokens"]),
                       float(v["temperature"]), v.get("extra") or {})
              for k, v in data["models"].items()}
    for seat, keys in data["seats"].items():
        for k in keys:
            if k not in models:
                raise Refusal("ROSTER_UNKNOWN_MODEL", f"seat {seat} names {k}")
    return models, data["seats"]


def seat_models(models: dict, seats: dict, seat: str, allow_paid: bool) -> list[Model]:
    chosen = [models[k] for k in seats[seat] if allow_paid or models[k].cost == "free"]
    if not chosen:
        raise Refusal("NO_PERMITTED_MODEL", f"seat {seat}: every listed model is paid; pass --allow-paid")
    return chosen


class LiveProvider:
    def __init__(self, env: dict, timeout: float = 900.0):
        self.env, self.timeout = env, timeout
        self.ctx = ssl.create_default_context()
        self.calls = 0

    def _chat(self, m: Model, system: str, prompt: str) -> tuple[str, dict, str]:
        base, keyname = PROVIDERS[m.provider]
        if m.provider == "nvidia" and self.env.get("NVIDIA_BASE_URL"):
            base = self.env["NVIDIA_BASE_URL"].rstrip("/")
        key = self.env.get(keyname, "")
        if not key:
            raise RuntimeError(f"{keyname} not set")
        messages = ([{"role": "system", "content": system}] if system else []) + \
                   [{"role": "user", "content": prompt}]
        payload = {"model": m.model, "messages": messages, "max_tokens": m.max_tokens,
                   "temperature": m.temperature, **m.extra}
        req = urllib.request.Request(
            base + "/chat/completions", data=json.dumps(payload).encode("utf-8"),
            headers={"Authorization": f"Bearer {key}", "Content-Type": "application/json",
                     "User-Agent": "omega-engine-v0", "X-Title": "omega-engine-v0"})
        raw = json.loads(urllib.request.urlopen(req, timeout=self.timeout, context=self.ctx).read())
        choice = (raw.get("choices") or [{}])[0]
        content = (choice.get("message") or {}).get("content")
        text = content if isinstance(content, str) else ""
        if not text.strip():
            raise RuntimeError(f"empty content (finish={choice.get('finish_reason')}, usage={raw.get('usage')})")
        return text, raw.get("usage") or {}, str(choice.get("finish_reason"))

    def complete(self, seat: str, candidates: list[Model], system: str, prompt: str) -> Reply:
        errors = []
        for m in candidates:
            for attempt in range(2):
                self.calls += 1
                try:
                    text, usage, finish = self._chat(m, system, prompt)
                    return Reply(text, m.key, usage, finish, errors)
                except urllib.error.HTTPError as exc:
                    body = exc.read().decode("utf-8", "replace")[:200]
                    errors.append(f"{m.key}: HTTP {exc.code}: {body}")
                    if exc.code in (429, 500, 502, 503, 504) and attempt == 0:
                        time.sleep(10)
                        continue
                    break
                except Exception as exc:
                    errors.append(f"{m.key}: {type(exc).__name__}: {str(exc)[:200]}")
                    break
        raise Refusal("PROVIDER_FAILED", "; ".join(errors))


class FakeProvider:
    """Scripted replies per seat, for offline tests. A reply may be a callable(prompt)."""

    def __init__(self, scripts: dict):
        self.scripts = {k: list(v) for k, v in scripts.items()}
        self.log: list[tuple[str, str]] = []

    @property
    def calls(self) -> int:
        return len(self.log)

    def complete(self, seat: str, candidates: list[Model], system: str, prompt: str) -> Reply:
        self.log.append((seat, prompt))
        queue = self.scripts.get(seat) or []
        if not queue:
            raise Refusal("PROVIDER_FAILED", f"no scripted reply for seat {seat}")
        item = queue.pop(0) if len(queue) > 1 else queue[0]
        text = item(prompt) if callable(item) else item
        return Reply(text, candidates[0].key, {"fake": True}, "stop")


def fill(template: str, mapping: dict) -> str:
    def sub(m):
        if m.group(1) not in mapping:
            raise Refusal("UNFILLED_PLACEHOLDER", m.group(0))
        return str(mapping[m.group(1)])
    return re.sub(r"\{\{([A-Z_0-9]+)\}\}", sub, template)


def bullets(items: list, fmt) -> str:
    return "\n".join(fmt(i) for i in items) if items else "(none)"


def next_round_number(root: Path = ROOT) -> int:
    nums = [int(m.group(1)) for p in root.glob("round_*")
            if (m := re.fullmatch(r"round_(\d+)", p.name))]
    return (max(nums) if nums else 0) + 1


def latest_state(root: Path = ROOT) -> Path:
    found = sorted((int(m.group(1)), p) for p in root.glob("round_*/next_round.yaml")
                   if (m := re.fullmatch(r"round_(\d+)", p.parent.name)))
    return found[-1][1] if found else SEED_STATE


def validate_state(new, expected_round: int, prev: dict, harness_passed: bool) -> list[str]:
    errs: list[str] = []
    if not isinstance(new, dict):
        return ["state is not a mapping"]
    for k in STATE_KEYS:
        if k not in new:
            errs.append(f"missing key {k}")
    if errs:
        return errs
    if new["round"] != expected_round or isinstance(new["round"], bool):
        errs.append(f"round must be {expected_round}")
    if not isinstance(new["crucible"], str) or len(new["crucible"].strip()) < 100:
        errs.append("crucible must be a string of at least 100 characters")
    for k, need in (("mutagens", ("id", "text")), ("taboos", ("id", "text", "active")),
                    ("dead_ends", ("id", "text", "evidence")),
                    ("operons", ("id", "text", "scope", "status", "evidence")),
                    ("antibodies", ("id", "text", "active")), ("decisions", ("action", "target", "reason"))):
        items = new[k]
        if not isinstance(items, list):
            errs.append(f"{k} must be a list")
            continue
        seen = set()
        for i, it in enumerate(items):
            if not isinstance(it, dict):
                errs.append(f"{k}[{i}] is not a mapping")
                continue
            for f in need:
                if f not in it or it[f] in (None, ""):
                    errs.append(f"{k}[{i}] missing {f}")
            if "active" in it and not isinstance(it["active"], bool):
                errs.append(f"{k}[{i}].active must be true or false")
            text = str(it.get("text", ""))
            if re.fullmatch(r"\s*[A-Za-z]{1,3}\d{1,4}\s*", text):
                errs.append(f"{k}[{i}] text is a bare identifier")
            if "id" in it:
                if it["id"] in seen:
                    errs.append(f"{k} duplicate id {it['id']}")
                seen.add(it["id"])
        if k == "decisions":
            for i, it in enumerate(items):
                if isinstance(it, dict) and it.get("action") not in DECISION_ACTIONS:
                    errs.append(f"decisions[{i}].action must be one of {sorted(DECISION_ACTIONS)}")
    if isinstance(new["antibodies"], list):
        active = [a for a in new["antibodies"] if isinstance(a, dict) and a.get("active") is True]
        if not 1 <= len(active) <= MAX_ACTIVE_ANTIBODIES:
            errs.append(f"active antibodies must be between 1 and {MAX_ACTIVE_ANTIBODIES}, found {len(active)}")
    if isinstance(new["operons"], list):
        old_ids = {o.get("id") for o in prev.get("operons", []) if isinstance(o, dict)}
        for i, o in enumerate(new["operons"]):
            if not isinstance(o, dict):
                continue
            if o.get("status") not in OPERON_STATUS:
                errs.append(f"operons[{i}].status must be one of {sorted(OPERON_STATUS)}")
            if o.get("status") == "harness_checked" and o.get("id") not in old_ids and not harness_passed:
                errs.append(f"operons[{i}] is harness_checked but no harness receipt this round has verdict PASS")
    for k in ("harness_change_request", "notes"):
        if not isinstance(new[k], str):
            errs.append(f"{k} must be a string")
    return errs


def last_block(text: str, lang: str):
    blocks = re.findall(r"```" + lang + r"\s*\n(.*?)```", text, flags=re.S)
    return blocks[-1] if blocks else None


def candidate_sections(text: str) -> dict:
    parts = re.split(r"^###\s+Candidate\s+([A-Z])\b", text, flags=re.M)
    return {parts[i]: parts[i + 1] for i in range(1, len(parts) - 1, 2)}


def load_harness():
    spec = importlib.util.spec_from_file_location("crucible_test", HARNESS_PATH)
    mod = importlib.util.module_from_spec(spec)
    sys.modules["crucible_test"] = mod
    spec.loader.exec_module(mod)
    return mod


def harness_summary(receipts: dict) -> str:
    if not receipts:
        return "(no candidate reached the harness)"
    out = []
    for cid, r in sorted(receipts.items()):
        out.append(f"Candidate {cid}: verdict {r['verdict']}")
        for c in r["checks"]:
            if c["status"] != "PASS":
                out.append(f"  - {c['status']} {c['check']} ({c['antibody']}): {str(c['detail'])[:200]}")
    return "\n".join(out)


def clip(text: str, n: int) -> str:
    return text if len(text) <= n else text[:n] + f"\n[clipped by host at {n} characters]"


def run_round(state_path: Path, provider, models: dict, seats: dict, allow_paid: bool = False,
              dry_run: bool = False, root: Path = ROOT, harness=None) -> dict:
    prev = yaml.safe_load(state_path.read_text(encoding="utf-8"))
    n = next_round_number(root)
    nn = f"{n:03d}"
    rdir = root / f"round_{nn}"
    constructor_models = seat_models(models, seats, "constructor", allow_paid)
    opposer_models = seat_models(models, seats, "opposer", allow_paid)
    consolidator_models = seat_models(models, seats, "consolidator", allow_paid)

    tpl = lambda name: (TEMPLATES / name).read_text(encoding="utf-8")
    ids = lambda items: [i for i in items if isinstance(i, dict)]
    active_taboos = [t for t in ids(prev["taboos"]) if t.get("active")]
    p1 = fill(tpl("stage1_generator.md"), {
        "N": n,
        "INJECT_TABOOS": bullets(active_taboos, lambda t: f"- {t['text']}"),
        "INJECT_DEAD_ENDS_LIST": bullets(ids(prev["dead_ends"]), lambda d: f"- {d['text']}"),
        "INJECT_MUTAGENS": bullets(ids(prev["mutagens"]), lambda m: f"- {m['text']}"),
        "INJECT_MATHEMATICAL_OPERONS": bullets(
            ids(prev["operons"]), lambda o: f"- {o['text']} (scope: {o['scope']}; status: {o['status']})"),
        "INJECT_SINGLE_CRUCIBLE": prev["crucible"],
    })
    receipt = {"policy": "SPK-002-ENGINE", "authority": "None", "round": n,
               "started_utc": datetime.now(timezone.utc).isoformat(), "state_in": str(state_path),
               "state_in_sha256": sha256(state_path.read_bytes()), "calls": [], "harness": {},
               "terminal": None}
    rdir.mkdir(parents=True, exist_ok=False)
    receipt["prompt_files"] = {"01_constructor_prompt.md": put(rdir / "01_constructor_prompt.md", p1)}
    put(rdir / "00_state_in.yaml", state_path.read_text(encoding="utf-8"))
    if dry_run:
        receipt["terminal"] = "DRY_RUN"
        put(rdir / "round_receipt.json", json.dumps(receipt, indent=2))
        return receipt

    def call(seat, cands, system, prompt, tag):
        reply = provider.complete(seat, cands, system, prompt)
        rhash = put(rdir / f"{tag}_reply.md", reply.text)
        receipt["calls"].append({"tag": tag, "seat": seat, "model": reply.model_key, "usage": reply.usage,
                                 "finish": reply.finish, "reply_sha256": rhash,
                                 "failed_attempts": reply.errors})
        return reply

    try:
        c1 = call("constructor", constructor_models, "", p1, "01_constructor")
        ct = harness or load_harness()
        ext = ct.extract(str(rdir / "01_constructor_reply.md"), str(rdir / "candidates"))
        receipt["extract"] = ext
        sections = candidate_sections(c1.text)
        receipts = {}
        for path in sorted((rdir / "candidates").glob("candidate_*.py")) if (rdir / "candidates").exists() else []:
            cid = path.stem.split("_")[1]
            r = ct.evaluate(str(path), timeout=60)
            put(rdir / "candidates" / f"harness_{cid}.json", json.dumps(r, indent=2, default=str))
            receipts[cid] = r
            receipt["harness"][cid] = r["verdict"]
        critic_texts = {}
        antibodies = bullets([a for a in ids(prev["antibodies"]) if a.get("active")],
                             lambda a: f"- {a['text']}")
        numbered = "\n".join(f"{i}. {a['text']}" for i, a in
                             enumerate([a for a in ids(prev["antibodies"]) if a.get("active")], 1))
        for cid, r in sorted(receipts.items()):
            body = sections.get(cid, "(candidate prose not found)")
            code = (rdir / "candidates" / f"candidate_{cid}.py").read_text(encoding="utf-8")
            p3 = fill(tpl("stage3_critic.md"), {
                "CANDIDATE": clip(body, 12000) + "\n\nExtracted code:\n```python\n" + code + "```",
                "HARNESS_RECEIPT": harness_summary({cid: r}),
                "INJECT_ANTIBODIES": numbered or antibodies,
                "CANDIDATE_ID": cid})
            receipt["prompt_files"][f"03_critic_{cid}_prompt.md"] = put(rdir / f"03_critic_{cid}_prompt.md", p3)
            c3 = call("opposer", opposer_models, "", p3, f"03_critic_{cid}")
            critic_texts[cid] = c3.text
        harness_passed = any(r["verdict"] == "PASS" for r in receipts.values())
        base = {
            "N": n, "N_PLUS_1": n + 1, "N_FILE": nn,
            "STATE_YAML": state_path.read_text(encoding="utf-8"),
            "CONSTRUCTOR_REPLY": clip(c1.text, CONSTRUCTOR_CLIP),
            "HARNESS_SUMMARY": harness_summary(receipts),
            "CRITIC_REPLIES": "\n\n".join(f"#### Critic on candidate {c}\n{clip(t, CRITIC_CLIP)}"
                                          for c, t in sorted(critic_texts.items())) or "(no critic calls)"}
        p4 = fill(tpl("consolidator.md"), base)
        receipt["prompt_files"]["04_consolidator_prompt.md"] = put(rdir / "04_consolidator_prompt.md", p4)
        prompt, new_state, last_errs = p4, None, []
        for turn in range(MAX_REPAIR_TURNS + 1):
            c4 = call("consolidator", consolidator_models, "", prompt,
                      "04_consolidator" if turn == 0 else f"04_consolidator_repair{turn}")
            block = last_block(c4.text, "yaml")
            if block is None:
                last_errs = ["no fenced yaml block in reply"]
            else:
                try:
                    cand = yaml.safe_load(block)
                    last_errs = validate_state(cand, n + 1, prev, harness_passed)
                    if not last_errs:
                        new_state = cand
                        put(rdir / "next_round.yaml", block)
                        break
                except yaml.YAMLError as exc:
                    last_errs = [f"yaml parse error: {str(exc)[:300]}"]
            prompt = p4 + "\n\n## HOST FEEDBACK ON YOUR PREVIOUS REPLY\n" + \
                "\n".join(f"- {e}" for e in last_errs) + \
                "\nReturn a complete replacement state in one fenced yaml block."
            put(rdir / f"04_consolidator_repair{turn + 1}_prompt.md", prompt)
        if new_state is None:
            raise Refusal("CONSOLIDATOR_INVALID", "; ".join(last_errs))
        receipt["terminal"] = "COMPLETE"
    except Refusal as exc:
        receipt["terminal"] = f"REFUSED_{exc.code}"
        receipt["refusal_detail"] = exc.detail
    receipt["finished_utc"] = datetime.now(timezone.utc).isoformat()
    put(rdir / "round_receipt.json", json.dumps(receipt, indent=2, default=str))
    return receipt


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--state")
    r.add_argument("--rounds", type=int, default=1)
    r.add_argument("--dry-run", action="store_true")
    r.add_argument("--allow-paid", action="store_true")
    r.add_argument("--roster", default=str(ROSTER_PATH))
    sub.add_parser("roster")
    args = ap.parse_args(argv)
    models, seats = load_roster(Path(getattr(args, "roster", ROSTER_PATH)))
    if args.cmd == "roster":
        for k, m in models.items():
            print(f"{m.cost:<5} {m.provider:<10} {m.model}  [{k}]")
        print(json.dumps(seats, indent=2))
        return 0
    provider = None if args.dry_run else LiveProvider(load_env())
    state = Path(args.state) if args.state else latest_state()
    for _ in range(args.rounds):
        rec = run_round(state, provider, models, seats, args.allow_paid, args.dry_run)
        n = rec["round"]
        print(f"round_{n:03d}: {rec['terminal']} harness={rec['harness']} calls={len(rec['calls'])}")
        if args.dry_run:
            print((ROOT / f"round_{n:03d}" / "01_constructor_prompt.md").read_text(encoding="utf-8"))
            break
        if rec["terminal"] != "COMPLETE":
            print(rec.get("refusal_detail", ""))
            return 1
        state = ROOT / f"round_{n:03d}" / "next_round.yaml"
    return 0


if __name__ == "__main__":
    sys.exit(main())


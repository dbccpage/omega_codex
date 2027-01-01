"""Symbol Game runner: derive, validate, adjudicate, verify, acquire, rebuild, persist.

    python run.py --dry-run                         sizes and worst-case cost; no network
    python run.py --max-cost 1.00 --single-round    one live round
    python run.py --max-cost 1.00 --resume          up to the next five-round checkpoint
    python run.py --review                          replay every stored receipt and print the scores

Generations (NSE0_SGnnn.yaml) are the record. ledger.jsonl holds call metrics, never model text.
AuthorityEffect: None.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import time
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import nse
import verify
import woland
from woland import prime

HERE = Path(__file__).resolve().parent
API = "https://openrouter.ai/api/v1"
MODEL = "deepseek/deepseek-v4.1-flash-1214"
CHECKPOINT = 5
TRANSPORT_RETRIES, FORMAT_REPAIRS, MALFORMED_LIMIT, IDLE_LIMIT = 2, 2, 2, 2


class Stop(Exception):
    """A typed halt. ``code`` is one of the stop rules of the experiment."""

    def __init__(self, code: str, detail: str = ""):
        self.code, self.detail = code, detail
        super().__init__(f"{code}: {detail}" if detail else code)


class CallFailed(Exception):
    def __init__(self, code: str, retry: bool, billed: bool):
        self.code, self.retry, self.billed = code, retry, billed
        super().__init__(code)


# --- transport ------------------------------------------------------------------------------

class OpenRouter:
    """The one network boundary.

    omega_engine_woland/infrastructure/providers owns OpenRouter calls for this repository, but it
    imports omega_engine_governance, which is absent, so it cannot load. Replace this class with it
    once that package is back.
    """

    def __init__(self, env_file: Path):
        key = ""
        for line in env_file.read_text(encoding="utf-8-sig").splitlines() if env_file.is_file() else []:
            m = re.match(r"\s*(?:export\s+)?OPENROUTER_API_KEY\s*=\s*(.+?)\s*$", line)
            if m:
                key = m.group(1).strip("\"'")
        if not key:
            raise Stop("NO_CREDENTIAL", f"OPENROUTER_API_KEY not found in {env_file}")
        self._key = key

    def _open(self, path, body, timeout):
        headers = {"Content-Type": "application/json"}
        if body is not None:
            headers["Authorization"] = f"Bearer {self._key}"
        req = urllib.request.Request(API + path, None if body is None else json.dumps(body).encode(), headers)
        end, chunks = time.monotonic() + timeout, []
        try:
            with urllib.request.urlopen(req, timeout=min(timeout, 90)) as r:
                while chunk := r.read1(65536):
                    chunks.append(chunk)
                    if time.monotonic() > end or sum(map(len, chunks)) > 20_000_000:
                        raise CallFailed("TIMEOUT", True, True)
        except urllib.error.HTTPError as e:
            raise CallFailed(f"HTTP_{e.code}", e.code in (408, 429, 500, 502, 503), False) from None
        except (urllib.error.URLError, OSError) as e:
            raise CallFailed(f"TRANSPORT_{type(e).__name__}", True, True) from None
        try:
            return json.loads(b"".join(chunks))
        except ValueError:
            raise CallFailed("REPLY_NOT_JSON", True, True) from None

    def models(self) -> dict:
        """id -> canonical slug and the highest listed price per token, overrides included."""
        out = {}
        for m in self._open("/models", None, 60)["data"]:
            p = [m["pricing"], *m["pricing"].get("overrides", [])]
            out[m["id"]] = {"slug": m.get("canonical_slug"), "prompt": max(float(x["prompt"]) for x in p),
                            "completion": max(float(x["completion"]) for x in p)}
        return out

    def chat(self, body, timeout) -> dict:
        return self._open("/chat/completions", body, timeout)


# --- accounting -------------------------------------------------------------------------------

class Ledger:
    """Append-only call record. A reservation without a settlement counts as fully spent."""

    def __init__(self, path: Path, cap: float | None):
        self.path, self.cap, self.rows = path, cap, []
        if path.is_file():
            self.rows = [json.loads(l) for l in path.read_text(encoding="utf-8").splitlines() if l.strip()]

    def write(self, **row):
        row = {"at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), **row}
        with open(self.path, "a", encoding="utf-8", newline="\n") as f:
            f.write(json.dumps(row, ensure_ascii=False) + "\n")
            f.flush()
        self.rows.append(row)

    def spent(self) -> float:
        open_calls, total = {}, 0.0
        for r in self.rows:
            if r["event"] == "reserve":
                open_calls[r["call"]] = r["usd"]
            elif r["event"] == "settle":
                open_calls.pop(r["call"], None)
                total += r["charged_usd"]
        return total + sum(open_calls.values())

    def reserve(self, stage, usd) -> int:
        if self.cap is None or self.spent() + usd > self.cap:
            raise Stop("BUDGET_EXHAUSTED", f"spent {self.spent():.6f}, next call could cost {usd:.6f}, cap {self.cap}")
        call = 1 + sum(r["event"] == "reserve" for r in self.rows)
        self.write(event="reserve", call=call, stage=stage, usd=round(usd, 8))
        return call


class Caller:
    def __init__(self, cfg, transport, ledger):
        self.cfg, self.transport, self.ledger = cfg, transport, ledger
        listed = transport.models()
        for model in {cfg.derive_model, cfg.adjudicate_model, cfg.recon_model}:
            if model not in listed:
                raise Stop("MODEL_UNAVAILABLE", f"{model} is not listed by OpenRouter; no substitute is used")
        self.listed = listed

    def ask(self, stage, model, messages, want_json=False) -> dict:
        price, cfg = self.listed[model], self.cfg
        body = {"model": model, "messages": messages, "max_tokens": cfg.max_output_tokens, "usage": {"include": True},
                "reasoning": {"effort": cfg.effort},
                # Refuse any host charging more than the listed maximum the reservation assumes.
                "provider": {"require_parameters": True,
                             "max_price": {"prompt": price["prompt"] * 1e6, "completion": price["completion"] * 1e6}}}
        if want_json:
            body["response_format"] = {"type": "json_object"}
        # A token is at least one byte, so bytes bound prompt tokens. This is a bound, not a token count.
        worst = (sum(len(m["content"].encode()) for m in messages) + 64) * price["prompt"] + cfg.max_output_tokens * price["completion"]
        for attempt in range(TRANSPORT_RETRIES + 1):
            call = self.ledger.reserve(stage, worst)
            start = time.perf_counter()
            try:
                reply = self.transport.chat(body, cfg.timeout)
            except CallFailed as e:
                self.ledger.write(event="settle", call=call, stage=stage, model=model, error=e.code,
                                  charged_usd=round(worst, 8) if e.billed else 0.0, cost_reported=None,
                                  seconds=round(time.perf_counter() - start, 2))
                if not e.retry or attempt == TRANSPORT_RETRIES:
                    raise Stop("TRANSPORT_FAILED", e.code) from None
                time.sleep(cfg.backoff * 2 ** attempt)
                continue
            usage, choice = reply.get("usage") or {}, (reply.get("choices") or [{}])[0]
            cost = usage.get("cost")
            cost = float(cost) if isinstance(cost, (int, float)) and not isinstance(cost, bool) else None
            got = {"text": (choice.get("message") or {}).get("content") or "", "finish": choice.get("finish_reason"),
                   "model": reply.get("model"), "seconds": round(time.perf_counter() - start, 2), "cost": cost,
                   "in": usage.get("prompt_tokens"), "out": usage.get("completion_tokens"),
                   "reasoning": (usage.get("completion_tokens_details") or {}).get("reasoning_tokens"),
                   "cached": (usage.get("prompt_tokens_details") or {}).get("cached_tokens")}
            self.ledger.write(event="settle", call=call, stage=stage, model=got["model"], provider=reply.get("provider"),
                              finish=got["finish"], tokens_in=got["in"], tokens_out=got["out"], tokens_reasoning=got["reasoning"],
                              tokens_cached=got["cached"], cost_reported=cost, charged_usd=round(worst, 8) if cost is None else cost,
                              seconds=got["seconds"], reply_sha256=hashlib.sha256(got["text"].encode()).hexdigest())
            if got["model"] not in (model, price["slug"]):
                raise Stop("MODEL_SUBSTITUTED", f"asked {model}, answered {got['model']}")
            if cost is not None and cost > worst:
                raise Stop("COST_ABOVE_RESERVATION", f"call {call} reserved {worst:.6f}, billed {cost:.6f}")
            return got
        raise AssertionError("unreachable")

    def typed(self, stage, model, system, user, parser, want_json=False):
        """One answer that parses, with at most FORMAT_REPAIRS format repairs. Returns (parsed, text, calls)."""
        base = [{"role": "system", "content": system}, {"role": "user", "content": user}]
        messages, calls = base, []
        for attempt in range(FORMAT_REPAIRS + 1):
            got = self.ask(stage if not attempt else stage + ".repair", model, messages, want_json)
            calls.append(got)
            if got["finish"] == "length":
                problems, prior = ["the reply was cut off at the output limit; answer again, shorter"], []
            elif not got["text"].strip():
                problems, prior = ["the reply was empty"], []
            else:
                try:
                    return parser(got["text"]), got["text"], calls
                except nse.NseError as e:
                    problems, prior = e.problems[:12], [{"role": "assistant", "content": got["text"]}]
            self.ledger.write(event="malformed", stage=stage, problems=[p[:200] for p in problems])
            messages = base + prior + [{"role": "user", "content": "FORMAT REPAIR. The host could not read that reply:\n- "
                                        + "\n- ".join(problems) + "\nReturn the whole reply again in the required format. Change no mathematics."}]
        raise Stop("MALFORMED", f"{stage}: {problems[0][:200]}")


# --- one round ------------------------------------------------------------------------------------

def run_checks(response, ruling):
    jobs = [("r", v[0], v[1], v[2]) for v in response["v"]]
    for item in ruling["items"] if ruling else []:
        c = item["countercheck"]
        if c:
            c = c if isinstance(c, str) else json.dumps({k: v for k, v in c.items() if k != "kind"} if isinstance(c, dict) else c)
            jobs.append(("c", item["id"], "fin", c[:nse.MAX_PAYLOAD]))
    with ThreadPoolExecutor(3) as pool:
        done = list(pool.map(lambda j: verify.run_check(j[2], j[3]), jobs))
    receipts = {j[1]: r for j, r in zip(jobs, done) if j[0] == "r"}
    counters = {j[1]: r for j, r in zip(jobs, done) if j[0] == "c"}
    return receipts, counters


def totals(calls):
    def add(key):
        vals = [c[key] for c in calls]
        return None if any(v is None for v in vals) else round(sum(vals), 8)
    return {"in": add("in"), "out": add("out"), "reasoning": add("reasoning"), "cost_usd": add("cost")}


def rebuild(packet, delta, ruling, gen, metrics):
    """P[n+1]: earlier text kept line for line, new rows appended, only the demand replaced."""
    system = nse.clean(packet["system_prompt"])
    head = system.split("\n", 2)
    head[0] = re.sub(r"SG\d+", f"SG{gen + 1:03d}", head[0], count=1)
    head[1] = re.sub(r"parent: SG\d+", f"parent: SG{gen:03d}", head[1], count=1)
    system = "\n".join(head)
    for header, key in (("  OPERADS:", "op"), ("  ANTIBODIES:", "ab"), ("  WITNESS BANK:", "o"), ("ACQUIRED RESULTS:", "w"),
                        ("LOCAL ASSUMPTIONS:", "a"), ("DDC TAPE:", "t"), ("EQUIVALENCE RECEIPTS:", "eq"),
                        ("PROPOSED CORRECTIONS:", "cr"), ("UNRESOLVED OBLIGATIONS:", "u"), ("VERIFICATION RECEIPTS:", "v")):
        system = nse.append_rows(system, header.strip(), delta[key])
    system = nse.append_rows(system, "ROUND METRICS:", [f"m{gen:03d} | {json.dumps(metrics, ensure_ascii=False)}"])
    n = f"{gen + 1:03d}"
    demand = re.sub(r"^(\s*q\d+\s*:\s*)+", "", nse.clean(ruling["next_demand"]).strip())  # the host numbers demands
    user = (f"<<sg><{n}>><<m><0><1><3>><<q><{n}>>\nq{n}: {demand}\n"
            f"EXECUTION: delta only, under UPDATE CONTRACT and HOST INTERFACE h1, h2. Reuse ledger entries by ID. Parent demand q{gen:03d}; "
            "its open parts are in UNRESOLVED OBLIGATIONS. Put a check in every move that a check can settle; "
            "general claims need lean. 800 tokens + essential proof.\n"
            f"OPEN TARGETS: {', '.join(nse.open_targets(system)) or 'none'}\n{nse.REPLY_LINE}\n")
    new = nse.check_packet({"system_prompt": nse.clean(system), "user_prompt": user})
    nse.guard(packet["system_prompt"], new["system_prompt"])
    return new


def score(gen, packet, response, ruling, delta, receipts, counters, calls, verify_seconds, cfg, spent):
    log = delta["log"]
    def tally(kinds, status):
        return sum(e["kind"] in kinds and e["status"] == status for e in log)
    fresh = [e for e in log if e["status"] in ("admitted", "candidate")]
    levels = {}
    for e in fresh:
        levels[e["level"][:2]] = levels.get(e["level"][:2], 0) + 1
    per = {k: {s: tally((k,), s) for s in ("admitted", "candidate", "unresolved", "rejected", "duplicate") if tally((k,), s)}
           for k in ("w", "o", "op", "ab")}
    derive, judge = calls
    added = sum(len("\n".join(delta[k]).encode()) for k in ("op", "ab", "w", "o", "a", "t", "eq", "cr", "u", "v"))
    nid = [e["id"] for e in fresh]
    fixes = [s for s in delta["t"] if s.split(" | ")[3] == "E"]
    return {
        "V": levels, "N": None, "N_rule": "distinct new checks behind admitted rows",
        "C": {"prompt_bytes": len((packet["system_prompt"] + packet["user_prompt"]).encode()), "prompt_tokens": derive[0]["in"],
              "delta_bytes": added, "duplicates_collapsed": len(delta["eq"]), "round_trip": True},
        "O": {"new_obligations": len(delta["u"]), "unresolved_rows": sum(e["status"] == "unresolved" for e in log),
              "rejected_rows": sum(e["status"] == "rejected" for e in log)},
        "L": {"derive_s": round(sum(c["seconds"] for c in derive), 2), "adjudicate_s": round(sum(c["seconds"] for c in judge), 2),
              "verify_s": round(verify_seconds, 2)},
        "B": totals(derive + judge), "demand": f"q{gen:03d}", "models": [derive[-1]["model"], judge[-1]["model"]],
        "rows": per, "new_ids": nid, "admitted_ids": [e["id"] for e in log if e["status"] == "admitted"], "operads_reused": [o for o in ruling["operads_reused"] if o in nse.ledger_ids(packet["system_prompt"])],
        "antibodies_triggered": sorted({a for e in log for a in e["antibodies"]}),
        "antibodies_confirmed": sorted({a for e in log if e["confirmed"] and e["status"] == "rejected" for a in e["antibodies"]}),
        "repairs": {"format": len(derive) + len(judge) - 2, "ddc_exact_lawful": sum("lawful" == s.rsplit(": ", 1)[-1] for s in fixes),
                    "ddc_exact_refused": sum("refused" in s.rsplit(" | ", 1)[-1] for s in fixes)},
        "checks": {r: sum(x["result"] == r for x in [*receipts.values(), *counters.values()]) for r in ("pass", "fail", "error")},
        "moves": {"played": sum(len(response[k]) for k in ("a", "w", "o", "op", "ab", "t", "u", "cr")), "refused": response["refused"]},
        "demand_preserved": ruling["demand_preserved"], "reject_all": ruling["reject_all"], "cumulative_usd": round(spent, 8),
    }


def play_round(path: Path, packet: dict, caller: Caller, cfg) -> tuple[Path, dict, dict]:
    gen = nse.generation(packet)
    response, _, derive = caller.typed(f"q{gen:03d}.derive", cfg.derive_model, packet["system_prompt"], packet["user_prompt"],
                                       lambda t: nse.parse_moves(t, packet["system_prompt"]), True)
    known = nse.ledger_ids(packet["system_prompt"])
    ruling, _, judge = caller.typed(f"q{gen:03d}.adjudicate", cfg.adjudicate_model, woland.system_prompt(),
                                    woland.user_prompt(packet, woland.render(response)), lambda t: woland.parse(t, response, known), True)
    start = time.perf_counter()
    receipts, counters = run_checks(response, ruling)
    seconds = time.perf_counter() - start
    delta = woland.dispose(gen, packet, response, ruling, receipts, counters)
    metrics = score(gen, packet, response, ruling, delta, receipts, counters, (derive, judge), seconds, cfg, caller.ledger.spent())
    # N is read off the rebuilt text, so a reader of the YAML can recompute it.
    metrics["N"] = nse.acquired(rebuild(packet, delta, ruling, gen, metrics)["system_prompt"], gen)
    old = {k: nse.acquired(packet["system_prompt"], int(k[1:])) for k, m in nse.json_rows(packet["system_prompt"], "ROUND METRICS:")
           if "N_rule" not in m}
    if old:
        metrics["N_restated"] = old  # rounds written when N still counted rows
    new = rebuild(packet, delta, ruling, gen, metrics)
    # Prime 001: every stable ID and demand must survive transport into the next generation.
    old_ids = tuple(dict.fromkeys(known))
    state = {i: 1 for i in nse.ledger_ids(new["system_prompt"])}
    sound, _, losses = prime.check_adapter(prime.AdapterContract(f"SG{gen:03d}", f"SG{gen + 1:03d}", (), (), old_ids, (), (), ()),
                                           {i: 1 for i in old_ids}, state)
    if not sound:
        raise Stop("UNLICENSED_CHANGE", "; ".join(losses[:3]))
    out = nse.persist(cfg.out / f"NSE0_SG{gen + 1:03d}.yaml", new)
    caller.ledger.write(event="round", demand=f"q{gen:03d}", parent=path.name, child=out.name,
                        child_sha256=hashlib.sha256(out.read_bytes()).hexdigest())
    return out, nse.load(out), metrics


# --- the loop ------------------------------------------------------------------------------------------

def generations(out: Path) -> list[tuple[int, Path]]:
    found = [(int(m.group(1)), p) for p in out.glob("NSE*_SG*.yaml") if (m := re.fullmatch(r"NSE\d+_SG(\d+)\.yaml", p.name))]
    return sorted(found)


def open_state(cfg) -> tuple[Path, dict]:
    """The seed, or with --resume the newest generation descended from it."""
    path, packet = cfg.seed, nse.load(cfg.seed)
    gen = nse.generation(packet)
    later = [(g, p) for g, p in generations(cfg.out) if g > gen]
    if later and not cfg.resume:
        raise Stop("GENERATIONS_EXIST", f"{later[-1][1].name} exists; pass --resume")
    if later:
        path, packet = later[-1][1], nse.load(later[-1][1])
    if not nse.host_ready(packet["system_prompt"]):
        ready = cfg.out / f"{path.stem}_h2.yaml"
        new = nse.add_host_blocks(packet)
        if ready.is_file():
            if nse.load(ready) != nse.check_packet({k: nse.clean(v) for k, v in new.items()}):
                raise Stop("UNLICENSED_CHANGE", f"{ready.name} differs from the seed plus the host interface")
        elif not cfg.dry_run:
            nse.persist(ready, new)
        path, packet = ready, new
    return path, packet


def play(cfg, transport=None) -> dict:
    """Up to ``cfg.rounds`` rounds, never past a five-round checkpoint. Returns a report, never raises Stop."""
    report = {"rounds": [], "stop": None}
    ledger = Ledger(cfg.out / "ledger.jsonl", cfg.max_cost)
    try:
        broken = verify.self_test()
        if broken:
            raise Stop("VERIFIER_DEFECT", "; ".join(broken))
        path, packet = open_state(cfg)
        history = [m for _, m in nse.json_rows(packet["system_prompt"], "ROUND METRICS:")]
        if history and len(history) % CHECKPOINT == 0 and not cfg.reviewed:
            raise Stop("HUMAN_REVIEW", f"{path.name} is a checkpoint; pass --reviewed after review")
        caller = Caller(cfg, transport or OpenRouter(cfg.env_file), ledger)
        malformed, left = 0, min(1 if cfg.single_round else cfg.rounds, CHECKPOINT - len(history) % CHECKPOINT)
        while left:
            try:
                path, packet, metrics = play_round(path, packet, caller, cfg)
            except Stop as e:
                if e.code != "MALFORMED":
                    raise
                malformed += 1
                ledger.write(event="refused_round", demand=f"q{nse.generation(packet):03d}", reason=e.detail[:200])
                if malformed >= MALFORMED_LIMIT:
                    raise Stop("REPEATED_MALFORMED", e.detail) from None
                continue
            malformed, left = 0, left - 1
            history.append(metrics)
            report["rounds"].append(metrics)
            print(f"{path.name}: V={metrics['V']} N={metrics['N']} O={metrics['O']} B={metrics['B']}", flush=True)
            if not metrics["demand_preserved"]:
                raise Stop("DEMAND_FIDELITY_LOST", f"adjudicator: the reply to {metrics['demand']} did not keep its demand")
            if left and len(history) >= IDLE_LIMIT and not any(m["N"] or m["new_ids"] for m in history[-IDLE_LIMIT:]):
                raise Stop("NO_ACQUISITION", f"{IDLE_LIMIT} rounds in a row acquired nothing")
            # Prime 002. No lift or carrier change is made here, so minimal_lift holds vacuously.
            if left and not prime.PrimeTriadEngine(budget=1, delta_control=1).can_continue(
                    len(history), has_obligation=bool(packet["user_prompt"].strip()), has_witness=path.is_file(),
                    next_carrier_declared=True, adapter_sound=True, detector_adequate=True, minimal_lift=True,
                    skeleton_preserved=True, budget_remains=ledger.spent() < cfg.max_cost):
                raise Stop("BUDGET_EXHAUSTED", "Prime 002 refuses continuation")
        if len(history) % CHECKPOINT == 0:
            if not cfg.no_reconstruction:
                report["reconstruction"] = reconstruct(cfg, caller, packet, history[-CHECKPOINT:])
            raise Stop("HUMAN_REVIEW", f"checkpoint at {path.name}")
        report["stop"] = "ROUNDS_DONE"
    except Stop as e:
        report["stop"], report["detail"] = e.code, e.detail
    except nse.NseError as e:
        report["stop"], report["detail"] = "UNLICENSED_CHANGE" if "UNLICENSED" in str(e) else "PACKET_REFUSED", str(e)[:400]
    report["spent_usd"] = round(ledger.spent(), 8)
    ledger.write(event="stop", code=report["stop"], detail=report.get("detail", "")[:300])
    return report


# --- reconstruction -----------------------------------------------------------------------------------------

def _compare(text):
    try:
        d = json.loads(text)
        arms = {a: [{k: i[k] for k in ("id", "recovered", "equivalent", "extra_assumptions", "proof_complete")} for i in d[a]["items"]]
                for a in ("independent", "assisted")}
        return {a: {"items": arms[a], "new_errors": [str(x)[:300] for x in d[a]["new_errors"]],
                    "operads_reused": [str(x) for x in d[a]["operads_reused"]]} for a in arms}
    except (ValueError, KeyError, TypeError) as e:
        raise nse.NseError(f"comparison malformed: {type(e).__name__} {e}") from None


def reconstruct(cfg, caller, packet, block) -> dict:
    """Ask one earlier demand again, without and with what was acquired since, and compare."""
    target = next((m for m in block if "F3" in m["V"]), None) or next((m for m in block if m["new_ids"]), None)
    if target is None:
        return {"status": "nothing was acquired, so there is nothing to reconstruct"}
    gen = int(target["demand"][1:])
    source = next(p for p in (cfg.out / f"NSE0_SG{gen:03d}{end}.yaml" for end in ("_h2", "_h1", "")) if p.is_file())
    then = nse.add_host_blocks(nse.load(source))  # both arms answer in the same format
    wanted = set(target["new_ids"])
    rows = [l.strip() for l in packet["system_prompt"].split("\n") if l.strip().split(" | ")[0] in wanted]
    receipts = [f"{i} | {json.dumps(r)}" for i, r in nse.json_rows(packet["system_prompt"], "VERIFICATION RECEIPTS:") if i.startswith(f"v{gen:03d}.")]
    out = {"demand": target["demand"], "target_ids": sorted(wanted), "arms": {},
           "independent_source": f"{source.name}: written before the target existed, so no answer-bearing entry is present"}
    texts = {}
    for arm, system in (("independent", then["system_prompt"]), ("assisted", packet["system_prompt"])):
        try:
            response, _, calls = caller.typed(f"recon.{arm}", cfg.recon_model, system, then["user_prompt"],
                                              lambda t: nse.parse_moves(t, system), True)
        except Stop as e:
            if e.code != "MALFORMED":
                raise
            out["arms"][arm] = {"status": "malformed", "detail": e.detail}
            continue
        texts[arm] = woland.render(response)
        checks, _ = run_checks(response, None)
        out["arms"][arm] = {"status": "answered", "B": totals(calls), "seconds": sum(c["seconds"] for c in calls),
                            "checks": {k: {r: sum(c["kind"] == k and c["result"] == r for c in checks.values()) for r in ("pass", "fail", "error")}
                                       for k in sorted({c["kind"] for c in checks.values()})}}
    if len(texts) == 2:
        system = ("Compare two reconstructions with earlier acquired mathematics. AuthorityEffect: None. Re-derive before you call anything equivalent. "
                  "Equivalent means each statement implies the other under the same assumptions. Return one JSON object: "
                  '{"independent": {"items": [{"id": "...", "recovered": true, "equivalent": false, "extra_assumptions": "none", "proof_complete": false}], '
                  '"new_errors": [], "operads_reused": []}, "assisted": {same shape}}. One item per target row in each arm.')
        user = ("TARGET ROWS:\n" + "\n".join(rows) + "\nTARGET RECEIPTS:\n" + "\n".join(receipts) +
                f"\nINDEPENDENT REPLY:\n{texts['independent']}\nASSISTED REPLY:\n{texts['assisted']}\n")
        out["comparison"], _, calls = caller.typed("recon.compare", cfg.adjudicate_model, system, user, _compare, True)
        out["comparison_basis"] = "model-judged; the check counts above are host-run"
        out["comparison_B"] = totals(calls)
    path = cfg.out / f"checkpoint_SG{nse.generation(packet):03d}.json"
    with open(path, "x", encoding="utf-8", newline="\n") as f:
        json.dump(out, f, indent=1, ensure_ascii=False)
    return out


def review(cfg) -> int:
    """Re-run every stored receipt of the newest generation and print the score vectors."""
    path = generations(cfg.out)[-1][1]
    system = nse.load(path)["system_prompt"]
    rows = nse.json_rows(system, "VERIFICATION RECEIPTS:")
    with ThreadPoolExecutor(3) as pool:
        again = list(pool.map(lambda r: verify.run_check(r[1]["kind"], r[1]["payload"]), rows))
    wrong = [i for (i, r), a in zip(rows, again) if (a["result"], a["sha256"]) != (r["result"], r["sha256"])]
    print(f"{path.name}: {len(rows)} receipts re-run, {len(wrong)} differ {wrong}")
    for rid, m in nse.json_rows(system, "ROUND METRICS:"):
        print(rid, json.dumps({k: m[k] for k in "VNCOLB"}), "ids", m["new_ids"])
    print(f"spent {Ledger(cfg.out / 'ledger.jsonl', None).spent():.6f} USD")
    return 1 if wrong else 0


def dry_run(cfg) -> int:
    path, packet = open_state(cfg)
    size = len((packet["system_prompt"] + packet["user_prompt"]).encode())
    judge = len((woland.system_prompt() + woland.user_prompt(packet, "")).encode())
    print(f"next request from {path.name}: derive {size} bytes, adjudicate {judge} bytes plus the reply; output cap {cfg.max_output_tokens} tokens each")
    print("verifier self-test:", verify.self_test() or "pass")
    return 0


def config(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--seed", type=Path, default=HERE / "NSE0_SG008.yaml")
    p.add_argument("--out", type=Path, default=HERE, help="folder for generations and ledger.jsonl")
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--derive-model", default=MODEL)
    p.add_argument("--adjudicate-model", default=MODEL)
    p.add_argument("--recon-model", default=MODEL)
    p.add_argument("--max-cost", type=float, default=None, help="USD cap over the whole ledger; required for live calls")
    p.add_argument("--timeout", type=float, default=600)
    p.add_argument("--max-output-tokens", type=int, default=32000)
    p.add_argument("--effort", choices=("none", "low", "high", "max"), default="high")
    p.add_argument("--env-file", type=Path, default=verify.REPO / ".env")
    for flag in ("dry-run", "resume", "single-round", "review", "reviewed", "no-reconstruction"):
        p.add_argument(f"--{flag}", action="store_true")
    cfg = p.parse_args(argv)
    cfg.backoff = 5
    if cfg.rounds < 1 or cfg.max_output_tokens < 1 or cfg.timeout <= 0:
        p.error("rounds, max-output-tokens and timeout must be positive")
    if not (cfg.dry_run or cfg.review) and (cfg.max_cost is None or cfg.max_cost <= 0):
        p.error("--max-cost is required for live calls")
    return cfg


def main(argv=None) -> int:
    sys.stdout.reconfigure(encoding="utf-8")
    cfg = config(argv)
    if cfg.review:
        return review(cfg)
    if cfg.dry_run:
        return dry_run(cfg)
    report = play(cfg)
    print(json.dumps(report, indent=1, ensure_ascii=False))
    return 0 if report["stop"] in ("HUMAN_REVIEW", "ROUNDS_DONE") else 1


if __name__ == "__main__":
    raise SystemExit(main())

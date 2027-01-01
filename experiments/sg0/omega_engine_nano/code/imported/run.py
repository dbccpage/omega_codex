"""Symbol Game runner: derive, validate, adjudicate, verify, acquire, rebuild, persist.

    python run.py --dry-run                         request sizes and verifier self-test; no network
    python -m unittest -v test_offline.py          offline end-to-end and regression tests
    python run.py --dry-run --finite-only           check without Lean isolation
    python run.py --review                          replay every stored receipt and print the scores

Generations (NSE0_SGnnn.yaml) are the record. ledger.jsonl holds call metrics, never model text.
AuthorityEffect: None.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from . import nse, verify, woland
from .woland import prime

HERE = Path(__file__).resolve().parents[3]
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
    """Live dispatch is deliberately unavailable until the canonical provider
    relay and a liability contract for the selected model are working.

    In particular, do not restore a direct Python HTTP fallback here. The
    scripted transport is the supported offline interface.
    """

    def __init__(self, env_file: Path):
        raise Stop("LIVE_TRANSPORT_UNAVAILABLE",
                   "Restore the canonical Woland provider relay and a verified model liability contract; "
                   "use the offline demo meanwhile.")


# --- accounting -------------------------------------------------------------------------------

class Ledger:
    """Append-only call record. A reservation without a settlement counts as fully spent."""

    def __init__(self, path: Path, cap: float | None):
        self.path, self.cap, self.rows = path, cap, []
        if path.is_file():
            try:
                self.rows = [json.loads(l) for l in path.read_text(encoding="utf-8").splitlines() if l.strip()]
                if any(not isinstance(r, dict) or not isinstance(r.get("event"), str) for r in self.rows):
                    raise ValueError("invalid row")
                self.spent()
            except (ValueError, TypeError, KeyError, OverflowError, UnicodeError, Stop):
                raise Stop("LEDGER_INVALID", "corrupt ledger; inspect before running") from None

    def write(self, **row):
        row = {"at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), **row}
        with open(self.path, "a", encoding="utf-8", newline="\n") as f:
            f.write(json.dumps(row, ensure_ascii=False, allow_nan=False) + "\n")
            f.flush()
            os.fsync(f.fileno())
        self.rows.append(row)

    def spent(self) -> float:
        open_calls, total, seen = {}, 0.0, set()
        for r in self.rows:
            if r["event"] == "reserve":
                amount = r["usd"]
                if not valid_cost(amount) or r["call"] in seen:
                    raise Stop("LEDGER_INVALID", "invalid or duplicate reservation")
                seen.add(r["call"])
                open_calls[r["call"]] = amount
            elif r["event"] == "settle":
                amount = r["charged_usd"]
                if r["call"] not in open_calls or not valid_cost(amount):
                    raise Stop("LEDGER_INVALID", "invalid or unmatched settlement")
                open_calls.pop(r["call"])
                total += amount
        return total + sum(open_calls.values())

    def reserve(self, stage, usd) -> int:
        if not valid_cost(usd) or not math.isfinite(usd * 100_000_000):
            raise Stop("PRICING_INVALID", "reservation must be finite and nonnegative")
        # Round UP at the recorded precision; never under-reserve on restart.
        usd = math.ceil(usd * 100_000_000) / 100_000_000
        if not valid_cost(self.cap) or self.spent() + usd > self.cap:
            raise Stop("BUDGET_EXHAUSTED", f"spent {self.spent():.6f}, next call could cost {usd:.6f}, cap {self.cap}")
        call = 1 + sum(r["event"] == "reserve" for r in self.rows)
        self.write(event="reserve", call=call, stage=stage, usd=round(usd, 8))
        return call


def valid_cost(value):
    return type(value) in (int, float) and math.isfinite(value) and value >= 0


class Caller:
    def __init__(self, cfg, transport, ledger):
        self.cfg, self.transport, self.ledger = cfg, transport, ledger
        listed = transport.models()
        for model in {cfg.derive_model, cfg.adjudicate_model, cfg.recon_model}:
            if model not in listed:
                raise Stop("MODEL_UNAVAILABLE", f"{model} is not listed by OpenRouter; no substitute is used")
            if any(not valid_cost(listed[model].get(k)) for k in ("prompt", "completion")):
                raise Stop("PRICING_INVALID", f"invalid price for {model}")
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
        # Offline fixture reservation estimate only. Real provider liability
        # requires the canonical bounded contract (context, prices, extra fees).
        worst = (sum(len(m["content"].encode()) for m in messages) + 64) * price["prompt"] + cfg.max_output_tokens * price["completion"]
        for attempt in range(TRANSPORT_RETRIES + 1):
            call = self.ledger.reserve(stage, worst)
            start = time.perf_counter()
            try:
                reply = self.transport.chat(body, cfg.timeout)
            except CallFailed as e:
                self.ledger.write(event="settle", call=call, stage=stage, model=model, error=e.code,
                                  charged_usd=math.ceil(worst * 1e8) / 1e8 if e.billed else 0.0, cost_reported=None,
                                  seconds=round(time.perf_counter() - start, 2))
                if not e.retry or attempt == TRANSPORT_RETRIES:
                    raise Stop("TRANSPORT_FAILED", e.code) from None
                time.sleep(cfg.backoff * 2 ** attempt)
                continue
            usage, choice = reply.get("usage") or {}, (reply.get("choices") or [{}])[0]
            cost = usage.get("cost")
            cost_invalid = cost is not None and not valid_cost(cost)
            cost = float(cost) if valid_cost(cost) else None
            got = {"text": (choice.get("message") or {}).get("content") or "", "finish": choice.get("finish_reason"),
                   "model": reply.get("model"), "seconds": round(time.perf_counter() - start, 2), "cost": cost,
                   "in": usage.get("prompt_tokens"), "out": usage.get("completion_tokens"),
                   "reasoning": (usage.get("completion_tokens_details") or {}).get("reasoning_tokens"),
                   "cached": (usage.get("prompt_tokens_details") or {}).get("cached_tokens")}
            self.ledger.write(event="settle", call=call, stage=stage, model=got["model"], provider=reply.get("provider"),
                              finish=got["finish"], tokens_in=got["in"], tokens_out=got["out"], tokens_reasoning=got["reasoning"],
                              tokens_cached=got["cached"], cost_reported=cost, charged_usd=math.ceil(worst * 1e8) / 1e8 if cost is None else cost,
                              seconds=got["seconds"], reply_sha256=hashlib.sha256(got["text"].encode()).hexdigest())
            if cost_invalid:
                raise Stop("BILL_INVALID", "provider reported an invalid cost; reservation charged")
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

def run_checks(response, ruling, *, finite_only=False):
    jobs = [("r", v[0], v[1], v[2]) for v in response["v"]]
    for item in ruling["items"] if ruling else []:
        c = item["countercheck"]
        if c:
            c = c if isinstance(c, str) else json.dumps({k: v for k, v in c.items() if k != "kind"} if isinstance(c, dict) else c)
            jobs.append(("c", item["id"], "fin", c[:nse.MAX_PAYLOAD]))
    with ThreadPoolExecutor(3) as pool:
        done = list(pool.map(lambda j: verify.run_check(j[2], j[3], allow_lean=not finite_only), jobs))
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
    demand = re.sub(r"^(\s*q\d+\s*:\s*)+", "", nse.clean(ruling["next_demand"]).strip())
    user = (f"<<sg><{n}>><<m><0><1><3>><<q><{n}>>\nq{n}: {demand}\n"
            f"EXECUTION: delta only, under UPDATE CONTRACT and HOST INTERFACE h1, h2. Reuse ledger entries by ID. Parent demand q{gen:03d}; "
            "its open parts are in UNRESOLVED OBLIGATIONS. Put a check in every move that a check can settle; "
            "general claims need lean. Finite countermodels must contain a false formula. Candidates and rejections are records, not premises. 800 tokens + essential proof.\n"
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
        "V": levels, "N": None, "N_rule": "distinct new checks behind admitted rows", "N_admitted": sum(e["status"] == "admitted" for e in fresh),
        "N_candidate": sum(e["status"] == "candidate" for e in fresh),
        "C": {"prompt_bytes": len((packet["system_prompt"] + packet["user_prompt"]).encode()), "prompt_tokens": derive[0]["in"],
              "delta_bytes": added, "duplicates_collapsed": len(delta["eq"]), "round_trip": True},
        "O": {"new_obligations": len(delta["u"]), "unresolved_rows": sum(e["status"] == "unresolved" for e in log),
              "rejected_rows": sum(e["status"] == "rejected" for e in log)},
        "L": {"derive_s": round(sum(c["seconds"] for c in derive), 2), "adjudicate_s": round(sum(c["seconds"] for c in judge), 2),
              "verify_s": round(verify_seconds, 2)},
        "B": totals(derive + judge), "demand": f"q{gen:03d}", "models": [derive[-1]["model"], judge[-1]["model"]],
        "rows": per, "new_ids": nid, "admitted_ids": [e["id"] for e in fresh if e["status"] == "admitted"], "operads_reused": [o for o in ruling["operads_reused"] if o in nse.ledger_ids(packet["system_prompt"])],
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
    if not ruling["demand_preserved"]:
        caller.ledger.write(event="refused_round", demand=f"q{gen:03d}", reason="demand fidelity lost")
        raise Stop("DEMAND_FIDELITY_LOST", f"adjudicator: the reply to q{gen:03d} did not keep its demand")
    start = time.perf_counter()
    receipts, counters = run_checks(response, ruling, finite_only=cfg.finite_only)
    seconds = time.perf_counter() - start
    delta = woland.dispose(gen, packet, response, ruling, receipts, counters)
    metrics = score(gen, packet, response, ruling, delta, receipts, counters, (derive, judge), seconds, cfg, caller.ledger.spent())
    metrics["N"] = nse.acquired(rebuild(packet, delta, ruling, gen, metrics)["system_prompt"], gen)
    old = {k: nse.acquired(packet["system_prompt"], int(k[1:]))
           for k, m in nse.json_rows(packet["system_prompt"], "ROUND METRICS:") if "N_rule" not in m}
    if old:
        metrics["N_restated"] = old
    new = rebuild(packet, delta, ruling, gen, metrics)
    # Prime 001: every stable ID and demand must survive transport into the next generation.
    old_ids = tuple(dict.fromkeys(known))
    state = {i: 1 for i in nse.ledger_ids(new["system_prompt"])}
    sound, _, losses = prime.check_adapter(prime.AdapterContract(f"SG{gen:03d}", f"SG{gen + 1:03d}", (), (), old_ids, (), (), ()),
                                           {i: 1 for i in old_ids}, state)
    if not sound:
        raise Stop("UNLICENSED_CHANGE", "; ".join(losses[:3]))
    out = nse.persist(cfg.out / f"NSE0_SG{gen + 1:03d}.yaml", new)
    caller.ledger.write(event="round", demand=f"q{gen:03d}", parent=path.name, parent_sha256=hashlib.sha256(path.read_bytes()).hexdigest(), child=out.name,
                        child_sha256=hashlib.sha256(out.read_bytes()).hexdigest())
    return out, nse.load(out), metrics


# --- the loop ------------------------------------------------------------------------------------------

def generations(out: Path) -> list[tuple[int, Path]]:
    found = [(int(m.group(1)), p) for p in out.glob("NSE0_SG*.yaml")
             if (m := re.fullmatch(r"NSE0_SG(\d+)\.yaml", p.name))]
    return sorted(found)


def validate_history(cfg, seed, later):
    """Check lineage BEFORE any dispatch, including exact ledger hashes."""
    ledger = Ledger(cfg.out / "ledger.jsonl", cfg.max_cost)
    rows = [r for r in ledger.rows if r.get("event") == "round"]
    parent = seed
    seed_packet = nse.load(seed)
    base_gen = nse.generation(seed_packet)
    for gen, path in later:
        if gen != nse.generation(nse.load(parent)) + 1:
            raise Stop("UNLICENSED_CHANGE", "generation gap")
        match = [r for r in rows if r.get("child") == path.name]
        if len(match) == 1 and match[0].get("parent") == f"{parent.stem}_h2.yaml":  # the one additive step between formats
            if not (cfg.out / match[0]["parent"]).is_file():
                raise Stop("UNLICENSED_CHANGE", "missing host-interface parent")
            parent, _ = with_host_blocks(cfg, parent, nse.load(parent))
        packet = nse.load(path)
        if nse.generation(packet) != gen or not nse.host_ready(packet["system_prompt"], moves=False):
            raise Stop("UNLICENSED_CHANGE", f"bad generation header in {path.name}")
        if not packet["system_prompt"].splitlines()[1].startswith(f"parent: SG{gen - 1:03d};"):
            raise Stop("UNLICENSED_CHANGE", f"bad parent header in {path.name}")
        nse.guard(nse.load(parent)["system_prompt"], packet["system_prompt"])
        history = nse.json_rows(packet["system_prompt"], "ROUND METRICS:")
        if len(history) != gen - base_gen + len(nse.json_rows(seed_packet["system_prompt"], "ROUND METRICS:")):
            raise Stop("UNLICENSED_CHANGE", f"round metrics do not match lineage in {path.name}")
        expected = hashlib.sha256(path.read_bytes()).hexdigest()
        # A crash after creating a child but before recording its receipt is
        # fail-closed; the operator must inspect that orphan, never auto-adopt it.
        if len(match) != 1 or match[0].get("parent") != parent.name or match[0].get("child_sha256") != expected:
            raise Stop("UNLICENSED_CHANGE", f"missing or mismatched round receipt for {path.name}")
        parent_sha = hashlib.sha256(parent.read_bytes()).hexdigest()
        # An explicit post-hoc anchor can certify an already recorded generation
        # from before parent digests were logged; it does not rewrite history.
        anchors = [r for r in ledger.rows if r.get("event") == "lineage_anchor"
                   and r.get("parent") == parent.name and r.get("child") == path.name
                   and r.get("parent_sha256") == parent_sha and r.get("child_sha256") == expected]
        if match[0].get("parent_sha256") != parent_sha and not (
                "parent_sha256" not in match[0] and len(anchors) == 1):
            raise Stop("UNLICENSED_CHANGE", f"parent digest mismatch for {path.name}")
        parent = path
    return parent, nse.load(parent)


def with_host_blocks(cfg, path, packet, endings=("_h2",)) -> tuple[Path, dict]:
    """The packet plus the host interface, stored beside it once and compared with it ever after."""
    for end in endings:
        ready, new = cfg.out / f"{path.stem}{end}.yaml", nse.add_host_blocks(packet, moves=end == "_h2")
        if ready.is_file():
            if nse.load(ready) != nse.check_packet({k: nse.clean(v) for k, v in new.items()}):
                raise Stop("UNLICENSED_CHANGE", f"{ready.name} differs from {path.name} plus the host interface")
            return ready, new
    ready, new = cfg.out / f"{path.stem}_h2.yaml", nse.add_host_blocks(packet)
    if not cfg.dry_run and not cfg.review:
        nse.persist(ready, new)
    return ready, new


def open_state(cfg) -> tuple[Path, dict]:
    """The seed, or with --resume a verified contiguous chain from the seed."""
    path, packet = cfg.seed, nse.load(cfg.seed)
    gen = nse.generation(packet)
    later = [(g, p) for g, p in generations(cfg.out) if g > gen]
    if later and not cfg.resume:
        raise Stop("GENERATIONS_EXIST", f"{later[-1][1].name} exists; pass --resume")
    if not nse.host_ready(packet["system_prompt"]):
        if later and not any((cfg.out / f"{path.stem}{e}.yaml").is_file() for e in ("_h2", "_h1")):
            raise Stop("UNLICENSED_CHANGE", "missing host-interface parent")
        path, packet = with_host_blocks(cfg, path, packet, ("_h2", "_h1"))
    if later:
        path, packet = validate_history(cfg, path, later)
    if not nse.host_ready(packet["system_prompt"]):
        path, packet = with_host_blocks(cfg, path, packet)
    return path, packet


def play(cfg, transport=None) -> dict:
    """Single writer per output directory; a crash leaves a reviewable lock."""
    cfg.out.mkdir(parents=True, exist_ok=True)
    lock = cfg.out / ".sg0.lock"
    try:
        fd = os.open(lock, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
    except FileExistsError:
        return {"rounds": [], "stop": "OUTPUT_LOCKED", "detail": "another run or stale crash lock; inspect before removing"}
    try:
        with os.fdopen(fd, "w") as f:
            f.write(str(os.getpid()))
        return _play(cfg, transport)
    finally:
        lock.unlink()


def _play(cfg, transport=None) -> dict:
    """Up to ``cfg.rounds`` rounds, never past a five-round checkpoint. Returns a report, never raises Stop."""
    report = {"rounds": [], "stop": None}
    cfg.out.mkdir(parents=True, exist_ok=True)
    try:
        ledger = Ledger(cfg.out / "ledger.jsonl", cfg.max_cost)
        ledger.spent()
    except Stop as e:
        return {"rounds": [], "stop": e.code, "detail": e.detail}
    try:
        broken = verify.self_test(require_lean=not cfg.finite_only)
        if broken:
            raise Stop("VERIFIER_DEFECT", "; ".join(broken))
        path, packet = open_state(cfg)
        history = [m for _, m in nse.json_rows(packet["system_prompt"], "ROUND METRICS:")]
        if history and len(history) % CHECKPOINT == 0 and not cfg.reviewed:
            raise Stop("HUMAN_REVIEW", f"{path.name} is a checkpoint; pass --reviewed after review")
        if len(history) >= IDLE_LIMIT and len(history) % CHECKPOINT and not any(m["N"] or m.get("new_ids") for m in history[-IDLE_LIMIT:]):
            raise Stop("NO_ACQUISITION", "prior rounds acquired nothing; inspect before continuing")
        if history and not all(m.get("demand_preserved") is True for m in history):
            raise Stop("DEMAND_FIDELITY_LOST", "history contains a lost-demand round")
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
            if len(history) % CHECKPOINT and len(history) >= IDLE_LIMIT and not any(m["N"] or m.get("new_ids") for m in history[-IDLE_LIMIT:]):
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

def _compare(text, wanted):
    try:
        d = json.loads(text)
        arms = {a: [{k: i[k] for k in ("id", "recovered", "equivalent", "extra_assumptions", "proof_complete")} for i in d[a]["items"]]
                for a in ("independent", "assisted")}
        for arm, items in arms.items():
            if sorted(i["id"] for i in items) != sorted(wanted):
                raise ValueError(f"{arm}: comparison must cover all target ids exactly once")
            if any(type(i[k]) is not bool for i in items for k in ("recovered", "equivalent", "proof_complete")):
                raise ValueError(f"{arm}: comparison flags must be Boolean")
            if any(not isinstance(i["extra_assumptions"], str) for i in items):
                raise ValueError(f"{arm}: extra_assumptions must be text")
            for key in ("new_errors", "operads_reused"):
                if not isinstance(d[arm][key], list) or any(not isinstance(x, str) for x in d[arm][key]):
                    raise ValueError(f"{arm}: {key} must be a list of strings")
        return {a: {"items": arms[a], "new_errors": [x[:300] for x in d[a]["new_errors"]],
                    "operads_reused": d[a]["operads_reused"]} for a in arms}
    except (ValueError, KeyError, TypeError) as e:
        raise nse.NseError(f"comparison malformed: {type(e).__name__} {e}") from None


def reconstruct(cfg, caller, packet, block) -> dict:
    """Ask one earlier demand again, without and with what was acquired since, and compare."""
    target = next((m for m in block if "F3" in m["V"]), None) or next((m for m in block if m.get("new_ids")), None)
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
        checks, _ = run_checks(response, None, finite_only=cfg.finite_only)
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
        out["comparison"], _, calls = caller.typed("recon.compare", cfg.adjudicate_model, system, user, lambda t: _compare(t, wanted), True)
        out["comparison_basis"] = "model-judged; the check counts above are host-run"
        out["comparison_B"] = totals(calls)
    path = cfg.out / f"checkpoint_SG{nse.generation(packet):03d}.json"
    with open(path, "x", encoding="utf-8", newline="\n") as f:
        json.dump(out, f, indent=1, ensure_ascii=False)
    return out


def review(cfg) -> int:
    """Re-run every stored receipt of the newest generation and print the score vectors."""
    cfg.resume = True
    if not generations(cfg.out):
        print("No stored generations to review")
        return 1
    path, packet = open_state(cfg)
    system = packet["system_prompt"]
    rows = nse.json_rows(system, "VERIFICATION RECEIPTS:")
    with ThreadPoolExecutor(3) as pool:
        again = list(pool.map(lambda r: verify.run_check(r[1]["kind"], r[1]["payload"], allow_lean=not cfg.finite_only), rows))
    wrong = [i for (i, r), a in zip(rows, again) if any(a.get(k) != r.get(k) for k in ("result", "sha256", "scope", "detail", "counterexample") if k in r)]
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
    broken = verify.self_test(require_lean=not cfg.finite_only)
    print("verifier self-test:", broken or ("pass (finite mode)" if cfg.finite_only else "pass"))
    return 1 if broken else 0


def config(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--seed", type=Path, default=HERE / "research_logs" / "NSE0_SG008.yaml")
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
    for flag in ("dry-run", "resume", "single-round", "review", "reviewed", "no-reconstruction", "finite-only"):
        p.add_argument(f"--{flag}", action="store_true")
    cfg = p.parse_args(argv)
    cfg.backoff = 5
    if cfg.rounds < 1 or cfg.max_output_tokens < 1 or not math.isfinite(cfg.timeout) or cfg.timeout <= 0:
        p.error("rounds, max-output-tokens and timeout must be positive")
    if not (cfg.dry_run or cfg.review) and (not valid_cost(cfg.max_cost) or cfg.max_cost <= 0):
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

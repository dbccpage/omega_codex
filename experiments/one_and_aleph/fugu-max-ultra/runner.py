"""Resumable round-robin between fugu-max-v1.0 and fugu-ultra-v2.0.

Uses experiments/anomalon/omega_engine_moscow/analyze_routine/llm_call.py.
Does not answer the mathematical question. Does not substitute models.
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path

MAX = "fugu-max-v1.0"
ULTRA = "fugu-ultra-v2.0"
MODELS = (MAX, ULTRA)
LLM_CALL = Path(
    r"C:\Users\a343o\source\repos\omega_codex_1\experiments\anomalon"
    r"\omega_engine_moscow\analyze_routine\llm_call.py"
)
SOURCE = Path(r"C:\Users\a343o\Downloads\fugu.md")
MARKER = "\n---\n\n# Instructions to Grok"
CALL_TIMEOUT = 3500.0
SUBPROCESS_TIMEOUT = 3700.0
# Published max_completion_tokens for fugu-max and fugu-ultra-v2 on OpenRouter.
MAX_COMPLETION_TOKENS = 128000

LEDGER_KEYS = (
    "admitted_primitives",
    "derived_structures",
    "necessity_witnesses",
    "successful_erasures",
    "rejected_erasures",
    "counterexamples",
    "surviving_conjectures",
    "unresolved_metatheoretical_commitments",
    "claims",
)


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def load_llm():
    spec = importlib.util.spec_from_file_location("oe_llm_call", LLM_CALL)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {LLM_CALL}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def participant_brief(source: Path) -> str:
    text = source.read_text(encoding="utf-8").replace("\r\n", "\n")
    idx = text.find(MARKER)
    if idx < 0:
        raise RuntimeError("participant brief marker missing in fugu.md")
    brief = text[:idx].rstrip() + "\n"
    if "Instructions to Grok" in brief or "FUGU_API_KEY" in brief:
        raise RuntimeError("participant brief contains controller instructions")
    if "lift" not in brief or "forget" not in brief:
        raise RuntimeError("participant brief is missing the fundamental question")
    return brief


FLASH = "deepseek/deepseek-v4-flash-0731"
CAPS = {
    MAX: 128000,
    ULTRA: 128000,
    FLASH: 384000,
}


def tag(model: str) -> str:
    return model.replace("/", "_").replace(":", "_")


def seats(round_no: int, final_round: int, models: tuple[str, str] = MODELS) -> tuple[str, ...]:
    first, second = models
    if round_no == 1 or round_no == final_round or round_no % 2 == 0:
        return models
    return (second, first)


def independent(round_no: int, final_round: int) -> bool:
    return round_no == 1 or round_no == final_round


def redact(text: str, secrets: list[str]) -> str:
    for secret in secrets:
        if len(secret) >= 8 and secret in text:
            text = text.replace(secret, "[REDACTED]")
    return text


def secrets_from_env(env: dict[str, str]) -> list[str]:
    return [v for v in env.values() if len(v) >= 8]


def extract_ledger_blocks(text: str) -> list[str]:
    blocks: list[str] = []
    for match in re.finditer(r"```ledger\s*\n(.*?)```", text, flags=re.DOTALL | re.IGNORECASE):
        blocks.append(match.group(1).strip("\n"))
    return blocks


def envelope(
    brief: str,
    round_no: int,
    final_round: int,
    model: str,
    other_response: str | None,
    ledger: str,
) -> str:
    withheld = other_response is None
    parts = [
        brief.rstrip(),
        "",
        "---",
        "",
        "# Controller envelope",
        "",
        f"Round: {round_no} of {final_round}",
        f"Participant: {model}",
        "AuthorityEffect: None.",
        "The controller will not change the model, the question, or the completion ceiling.",
        "Do not include instructions to the controller.",
        "",
        "Answer under the standing brief. The controller does not add mathematical premises.",
        "",
    ]
    if round_no == final_round:
        parts.append(
            "This is the final round. Produce the six deliverables named in the standing brief: "
            "ONE, ALEPH, COSMOS, MATHEMATICAL BOUNDARY, PHYSICAL BOUNDARY, and FORMAL ARTIFACTS."
        )
        parts.append("The other participant's final-round response is withheld.")
        parts.append("")
    if withheld:
        parts.append(
            "Other participant's same-round response: withheld. "
            "Use the standing brief and the accumulated ledger."
        )
    else:
        digest = sha256_text(other_response)
        parts.append(
            f"Other participant's latest response follows. sha256={digest}"
        )
        parts.append(f"##### OTHER LATEST RESPONSE BEGIN {digest}")
        parts.append(other_response.rstrip("\n"))
        parts.append(f"##### OTHER LATEST RESPONSE END {digest}")
    parts.append("")
    if ledger.strip():
        digest = sha256_text(ledger)
        parts.append(f"Accumulated mathematical ledger. sha256={digest}")
        parts.append(f"##### LEDGER BEGIN {digest}")
        parts.append(ledger.rstrip("\n"))
        parts.append(f"##### LEDGER END {digest}")
    else:
        parts.append("Accumulated mathematical ledger: empty.")
    parts.extend(
        [
            "",
            "Earlier responses stay on disk with the controller. "
            "If a counterexample must remain in play, repeat it in this round's ledger block.",
            "",
            "End with one fenced block tagged ledger. Its body is a JSON object with these keys:",
            ", ".join(LEDGER_KEYS) + ".",
            "Each claims item has statement and status.",
            "Status is one of PROVED, CHECKED, CONJECTURE, REFUTED, ASSUMED, OPEN.",
            "Emit this round's ledger contribution. The controller appends it and does not delete earlier blocks.",
            "",
        ]
    )
    return "\n".join(parts)


class Run:
    def __init__(
        self,
        root: Path,
        final_round: int,
        brief: str,
        secrets: list[str],
        models: tuple[str, str] = MODELS,
    ):
        self.root = root
        self.final_round = final_round
        self.brief = brief
        self.models = models
        self.secrets = secrets
        self.prompts = root / "prompts"
        self.responses = root / "responses"
        self.trace = root / "trace"
        self.ledger_dir = root / "ledger"
        self.finals = root / "finals"
        self.log_path = root / "run.log"
        self.state_path = root / "state.json"
        self.ledger_path = self.ledger_dir / "accumulated.md"
        self.narrative = self.trace / "narrative.md"

    def prepare(self) -> None:
        for path in (self.prompts, self.responses, self.trace, self.ledger_dir, self.finals):
            path.mkdir(parents=True, exist_ok=True)
        if not self.narrative.exists():
            self.narrative.write_text(self.trace_header(), encoding="utf-8", newline="\n")
        if not self.ledger_path.exists():
            self.ledger_path.write_text(
                "# Accumulated mathematical ledger\n\n"
                "Controller record. Blocks are copied from model responses. "
                "The controller does not add mathematical claims.\n\n",
                encoding="utf-8",
                newline="\n",
            )
        if not self.state_path.exists():
            self.write_state(
                {
                    "authority_effect": None,
                    "status": "running",
                    "rounds_target": self.final_round,
                    "completed_rounds": 0,
                    "brief_sha256": sha256_text(self.brief),
                    "models": list(self.models),
                    "max_tokens": {model: CAPS[model] for model in self.models},
                    "timeout_s": CALL_TIMEOUT,
                    "protocol": (
                        f"Round 1 independent, {self.models[0]} then {self.models[1]}. "
                        "Rounds 2 through 49 alternate the first speaker: even first model, odd second model. "
                        "The second speaker sees the first speaker's same-round response. "
                        "Round 50 independent finals. No model substitution."
                    ),
                    "started": utc_now(),
                }
            )

    def trace_header(self) -> str:
        return (
            "# ONE AND ALEPH narrative trace\n\n"
            "AuthorityEffect: None.\n\n"
            f"The controller schedules {self.models[0]} and {self.models[1]} through llm_call.py.\n"
            "Round 1 is independent. The second model's prompt does not contain the first model's round-1 response.\n"
            "Rounds 2-49: even rounds the first model speaks first; odd rounds the second model speaks first.\n"
            "The second speaker receives the first speaker's same-round response, "
            "the standing brief, and the accumulated ledger.\n"
            "Round 50 is independent. Neither final contains the other final.\n"
            "Each model is called at its published max_completion_tokens.\n"
            "Timeout per call is 3500 seconds.\n"
            "A failure is kept. The other model is not substituted.\n\n"
        )

    def log(self, message: str) -> None:
        line = f"{utc_now()} {message}\n"
        with self.log_path.open("a", encoding="utf-8", newline="\n") as handle:
            handle.write(line)

    def narrate(self, message: str) -> None:
        with self.narrative.open("a", encoding="utf-8", newline="\n") as handle:
            handle.write(message)
            if not message.endswith("\n"):
                handle.write("\n")

    def write_state(self, state: dict) -> None:
        tmp = self.state_path.with_suffix(".json.tmp")
        tmp.write_text(json.dumps(state, indent=2), encoding="utf-8", newline="\n")
        tmp.replace(self.state_path)

    def read_state(self) -> dict:
        return json.loads(self.state_path.read_text(encoding="utf-8"))

    def response_path(self, round_no: int, model: str) -> Path:
        return self.responses / f"r{round_no:02d}-{tag(model)}.md"

    def prompt_path(self, round_no: int, model: str) -> Path:
        return self.prompts / f"r{round_no:02d}-{tag(model)}.md"

    def ok_path(self, round_no: int, model: str) -> Path:
        return self.responses / f"r{round_no:02d}-{tag(model)}.ok.json"

    def fail_path(self, round_no: int, model: str) -> Path:
        return self.responses / f"r{round_no:02d}-{tag(model)}.FAILED.txt"

    def done(self, round_no: int, model: str) -> bool:
        return self.ok_path(round_no, model).is_file() and self.response_path(round_no, model).is_file()

    def ledger_text(self) -> str:
        if not self.ledger_path.is_file():
            return ""
        return self.ledger_path.read_text(encoding="utf-8")

    def other_latest(self, round_no: int, model: str, same_round_other: str | None) -> str | None:
        if same_round_other is not None:
            path = self.response_path(round_no, same_round_other)
            return path.read_text(encoding="utf-8")
        if round_no == 1:
            return None
        first, second = self.models
        other = second if model == first else first
        path = self.response_path(round_no - 1, other)
        if not path.is_file():
            raise RuntimeError(f"missing prior response {path}")
        return path.read_text(encoding="utf-8")

    def build_prompt(self, round_no: int, model: str, same_round_other: str | None) -> Path:
        other = self.other_latest(round_no, model, None if independent(round_no, self.final_round) else same_round_other)
        if independent(round_no, self.final_round):
            other = self.other_latest(round_no, model, None)
            if round_no == 1:
                other = None
        text = envelope(self.brief, round_no, self.final_round, model, other, self.ledger_text())
        path = self.prompt_path(round_no, model)
        path.write_text(text, encoding="utf-8", newline="\n")
        return path

    def record_failure(self, round_no: int, model: str, detail: str) -> None:
        detail = redact(detail, self.secrets)
        self.fail_path(round_no, model).write_text(detail, encoding="utf-8", newline="\n")
        state = self.read_state()
        state["status"] = "failed"
        state["failed_round"] = round_no
        state["failed_model"] = model
        state["failed_at"] = utc_now()
        self.write_state(state)
        self.log(f"FAILED round={round_no} model={model}")
        self.narrate(
            f"\n## r{round_no:02d} {model} FAILED {utc_now()}\n\n"
            f"Incomplete round. No model was substituted. See `{self.fail_path(round_no, model).name}`.\n"
        )
        print(f"FAILED round={round_no} model={model}", flush=True)

    def _transport_failure(self, detail: str) -> bool:
        if "HTTP " in detail:
            return False
        marks = (
            "IncompleteRead",
            "URLError",
            "timed out",
            "TimeoutExpired",
            "ConnectionReset",
            "RemoteDisconnected",
            "ConnectionAborted",
        )
        return any(mark in detail for mark in marks)

    def _archive_attempt(self, round_no: int, model: str, detail: str) -> Path:
        existing = sorted(self.responses.glob(f"r{round_no:02d}-{tag(model)}.attempt*.FAILED.txt"))
        path = self.responses / f"r{round_no:02d}-{tag(model)}.attempt{len(existing) + 1}.FAILED.txt"
        path.write_text(redact(detail, self.secrets), encoding="utf-8", newline="\n")
        return path

    def call_model(self, round_no: int, model: str, prompt: Path) -> bool:
        if self.done(round_no, model):
            self.log(f"SKIP round={round_no} model={model}")
            return True
        out = self.response_path(round_no, model)
        for try_no in (1, 2):
            if out.exists():
                out.unlink()
            started = utc_now()
            effort = "low" if model == FLASH else ""
            self.log(
                f"CALL round={round_no} model={model} try={try_no} max_tokens={CAPS[model]} reasoning_effort={effort or 'unset'}"
            )
            cmd = [
                "py",
                "-3.12",
                str(LLM_CALL),
                "--model",
                model,
                "--prompt-file",
                str(prompt),
                "--out",
                str(out),
                "--max-tokens",
                str(CAPS[model]),
                "--allow-paid",
                "--timeout",
                str(int(CALL_TIMEOUT)),
            ]
            if effort:
                cmd.extend(["--reasoning-effort", effort])
            child_env = os.environ.copy()
            child_env["PYTHONIOENCODING"] = "utf-8"
            child_env["PYTHONUNBUFFERED"] = "1"
            try:
                proc = subprocess.run(
                    cmd,
                    capture_output=True,
                    timeout=SUBPROCESS_TIMEOUT,
                    env=child_env,
                    check=False,
                )
                stdout = redact(proc.stdout.decode("utf-8", "replace"), self.secrets)
                stderr = redact(proc.stderr.decode("utf-8", "replace"), self.secrets)
                ended = utc_now()
                body = out.read_text(encoding="utf-8") if out.is_file() else ""
                failed = proc.returncode != 0 or not body.strip()
                detail = (
                    f"returncode={proc.returncode}\nstarted={started}\nended={ended}\n"
                    f"STDOUT\n{stdout}\nSTDERR\n{stderr}\n"
                )
            except subprocess.TimeoutExpired as exc:
                ended = utc_now()
                body = ""
                failed = True
                detail = f"subprocess timeout after {SUBPROCESS_TIMEOUT}s\nstarted={started}\nended={ended}\n{exc}"
            if failed:
                archived = self._archive_attempt(round_no, model, detail)
                if try_no == 1 and self._transport_failure(detail):
                    self.log(f"RETRY round={round_no} model={model} same_model=true archive={archived.name}")
                    self.narrate(
                        f"\n## r{round_no:02d} {model} transport retry {utc_now()}\n\n"
                        f"Attempt archived at `{archived.name}`. The same model is called again. "
                        "No model was substituted.\n"
                    )
                    continue
                self.record_failure(round_no, model, detail)
                return False
            ok_line = ""
            for line in stdout.splitlines():
                if line.startswith("OK "):
                    ok_line = line
            finish = ""
            usage: dict | str = {}
            match = re.search(r"finish=(\S+) chars=(\d+) usage=(.*)$", ok_line)
            if match:
                finish = match.group(1)
                raw_usage = match.group(3)
                try:
                    usage = json.loads(raw_usage)
                except json.JSONDecodeError:
                    usage = raw_usage
            sidecar = {
                "model": model,
                "round": round_no,
                "try": try_no,
                "finish": finish,
                "chars": len(body),
                "usage": usage,
                "ok_line": ok_line,
                "started": started,
                "ended": ended,
                "prompt_sha256": sha256_text(prompt.read_text(encoding="utf-8")),
                "response_sha256": sha256_text(body),
            }
            self.ok_path(round_no, model).write_text(
                json.dumps(sidecar, indent=2), encoding="utf-8", newline="\n"
            )
            self.log(f"OK round={round_no} model={model} try={try_no} finish={finish or 'unknown'} chars={len(body)}")
            self.narrate(
                f"\n## r{round_no:02d} {model} {ended}\n\n"
                f"- prompt: `{prompt.name}`\n"
                f"- response: `{out.name}`\n"
                f"- try: {try_no}\n"
                f"- finish: {finish or 'unknown'}\n"
                f"- chars: {len(body)}\n"
                f"- started: {started}\n"
                f"- ended: {ended}\n"
            )
            return True
        return False

    def append_ledger(self, round_no: int) -> None:
        marker = self.ledger_dir / f"r{round_no:02d}.appended"
        if marker.is_file():
            return
        chunks = [f"\n# Round {round_no}\n"]
        for model in seats(round_no, self.final_round, self.models):
            body = self.response_path(round_no, model).read_text(encoding="utf-8")
            blocks = extract_ledger_blocks(body)
            chunks.append(f"\n## {model}\n\n")
            if not blocks:
                chunks.append(
                    f"No ledger block in r{round_no:02d}-{model}.md. "
                    "The controller did not summarize the prose.\n"
                )
            else:
                for block in blocks:
                    chunks.append("```ledger\n" + block + "\n```\n\n")
        with self.ledger_path.open("a", encoding="utf-8", newline="\n") as handle:
            handle.write("".join(chunks))
        marker.write_text(utc_now(), encoding="utf-8", newline="\n")
        state = self.read_state()
        state["completed_rounds"] = round_no
        state["status"] = "running"
        self.write_state(state)
        self.log(f"LEDGER round={round_no}")

    def run(self) -> int:
        self.prepare()
        print(f"STARTED run={self.root}", flush=True)
        self.log(f"START rounds={self.final_round}")
        for round_no in range(1, self.final_round + 1):
            order = seats(round_no, self.final_round, self.models)
            if independent(round_no, self.final_round):
                prompts = {model: self.build_prompt(round_no, model, None) for model in order}
                for model in order:
                    if not self.call_model(round_no, model, prompts[model]):
                        return 1
            else:
                first, second = order
                if not self.call_model(round_no, first, self.build_prompt(round_no, first, None)):
                    return 1
                if not self.call_model(round_no, second, self.build_prompt(round_no, second, first)):
                    return 1
            self.append_ledger(round_no)
            if round_no == 1:
                print("ACTION_REQUIRED round=1 saved", flush=True)
        for model in self.models:
            src = self.response_path(self.final_round, model)
            dst = self.finals / f"{tag(model)}.md"
            dst.write_bytes(src.read_bytes())
        state = self.read_state()
        state["status"] = "done"
        state["ended"] = utc_now()
        self.write_state(state)
        done_text = (
            "status: complete\n"
            + "".join(f"final_{tag(model)}: finals/{tag(model)}.md\n" for model in self.models)
            + "ledger: ledger/accumulated.md\n"
            + "trace: trace/narrative.md\n"
            + "authority_effect: none\n"
        )
        (self.root / "DONE.txt").write_text(done_text, encoding="utf-8", newline="\n")
        self.log("DONE")
        self.narrate(f"\n## complete {utc_now()}\n\nBoth final answers are in finals/.\n")
        print(f"DONE rounds={self.final_round}", flush=True)
        return 0


def self_check() -> int:
    brief = participant_brief(SOURCE)
    assert independent(1, 50) and independent(50, 50)
    assert not independent(2, 50)
    assert seats(1, 50) == MODELS
    assert seats(2, 50) == MODELS
    assert seats(3, 50) == (ULTRA, MAX)
    assert seats(49, 50) == (ULTRA, MAX)
    assert seats(50, 50) == MODELS
    secret = "super-secret-value"
    assert redact(f"token {secret} end", [secret]) == "token [REDACTED] end"
    sample = "before\n```ledger\n{\"claims\":[]}\n```\nafter\n"
    assert extract_ledger_blocks(sample) == ['{"claims":[]}']
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        run = Run(root, 50, brief, [secret])
        run.prepare()
        run.build_prompt(1, MAX, None)
        run.build_prompt(1, ULTRA, None)
        max_prompt = run.prompt_path(1, MAX).read_text(encoding="utf-8")
        ultra_prompt = run.prompt_path(1, ULTRA).read_text(encoding="utf-8")
        assert "OTHER LATEST RESPONSE BEGIN" not in max_prompt
        assert "OTHER LATEST RESPONSE BEGIN" not in ultra_prompt
        assert "Instructions to Grok" not in max_prompt
        assert secret not in max_prompt
        (run.responses / "r01-fugu-ultra-v2.0.md").write_text(
            "ULTRA_ROUND1_SENTINEL\n", encoding="utf-8"
        )
        run.build_prompt(2, MAX, None)
        second_ready = run.prompt_path(2, MAX).read_text(encoding="utf-8")
        assert "ULTRA_ROUND1_SENTINEL" in second_ready
        (run.responses / "r02-fugu-max-v1.0.md").write_text(
            "MAX_ROUND2_SENTINEL\n```ledger\n{\"claims\":[]}\n```\n",
            encoding="utf-8",
        )
        run.build_prompt(2, ULTRA, MAX)
        ultra_r2 = run.prompt_path(2, ULTRA).read_text(encoding="utf-8")
        assert "MAX_ROUND2_SENTINEL" in ultra_r2
        assert "ULTRA_ROUND1_SENTINEL" not in run.prompt_path(1, ULTRA).read_text(encoding="utf-8")
    held = envelope(brief, 50, 50, MAX, None, "")
    assert "final-round response is withheld" in held
    assert "ONE, ALEPH, COSMOS" in held
    print("SELF_CHECK_OK")
    return 0


def acquire_lock(root: Path) -> None:
    root.mkdir(parents=True, exist_ok=True)
    lock = root / "runner.pid"
    if lock.is_file():
        raw = lock.read_text(encoding="utf-8").strip()
        if raw.isdigit() and _alive(int(raw)):
            raise SystemExit(f"runner already active pid={raw}")
    lock.write_text(str(os.getpid()), encoding="utf-8", newline="\n")


def _alive(pid: int) -> bool:
    if pid <= 0:
        return False
    import ctypes
    from ctypes import wintypes

    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
    kernel.OpenProcess.restype = wintypes.HANDLE
    kernel.GetExitCodeProcess.argtypes = [wintypes.HANDLE, ctypes.POINTER(wintypes.DWORD)]
    kernel.GetExitCodeProcess.restype = wintypes.BOOL
    kernel.CloseHandle.argtypes = [wintypes.HANDLE]
    handle = kernel.OpenProcess(0x1000, False, pid)
    if not handle:
        return False
    code = wintypes.DWORD()
    ok = kernel.GetExitCodeProcess(handle, ctypes.byref(code))
    kernel.CloseHandle(handle)
    return bool(ok) and code.value == 259


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--rounds", type=int, default=50)
    parser.add_argument("--self-check", action="store_true")
    parser.add_argument("--run-dir", default=r"C:\Users\a343o\Downloads\one-aleph-fugu")
    parser.add_argument("--second", default=ULTRA)
    args = parser.parse_args()
    if args.self_check:
        return self_check()
    if args.rounds < 1:
        raise SystemExit("rounds must be positive")
    root = Path(args.run_dir)
    acquire_lock(root)
    mod = load_llm()
    models = (MAX, args.second)
    known = {row[1] for row in mod.REGISTRY}
    missing = [model for model in models if model not in known]
    if missing:
        raise SystemExit(f"models missing from caller registry: {missing}")
    unknown_caps = [model for model in models if model not in CAPS]
    if unknown_caps:
        raise SystemExit(f"no published completion cap recorded for {unknown_caps}")
    env = mod.load_env(mod.repo_root() / ".env")
    if not env.get("FUGU_BASE_URL") or not env.get("FUGU_API_KEY"):
        raise SystemExit("Fugu credentials are not set in the checkout .env")
    if args.second.startswith("deepseek/") and not env.get("OPENROUTER_API_KEY"):
        raise SystemExit("OPENROUTER_API_KEY is not set in the checkout .env")
    brief = participant_brief(SOURCE)
    run = Run(root, args.rounds, brief, secrets_from_env(env), models)
    return run.run()


if __name__ == "__main__":
    raise SystemExit(main())

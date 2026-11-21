"""Replay the OWE-10 packet as one role-preserving Sakana conversation."""

import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import time
from datetime import datetime, timezone

RUN = Path(__file__).resolve().parent
PACKET = RUN.parents[1] / "owe_10_fugu_ultra_v2_prompts.md"
HELPER = Path(r"C:\Users\a343o\source\repos\omega_codex\fugu\ask_fugu.py")
MODEL = "fugu-ultra-v2.0"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def timestamp():
    return datetime.now(timezone.utc).isoformat()


def write_new(path, data):
    with path.open("xb") as file:
        file.write(data)
        file.flush()
        os.fsync(file.fileno())


def write_record(path, record):
    write_new(path, (json.dumps(record, indent=2, ensure_ascii=False) + "\n").encode())


class WindowRejected(Exception):
    """Sakana explicitly rejected this request and supplied a reset time."""


def reset_time(failure):
    message = failure.get("provider_error_message", "")
    if failure.get("http_status") == 429 and "Subscription window is exhausted" in message:
        match = re.search(r"Try again after (\d{4}-\d{2}-\d{2}T[\d:]+\+00:00)", message)
        if match:
            return datetime.fromisoformat(match.group(1))
    return None


def next_attempt(stem, expected):
    index = 0
    while True:
        prefix = stem if index == 0 else f"{stem}_retry_{index:02}"
        sent = RUN / (prefix + "_attempt.json")
        failure_file = RUN / (prefix + "_failure.json")
        if not sent.exists():
            return sent, failure_file
        if not failure_file.exists():
            raise RuntimeError(f"{prefix} has no definitive rejection or completed receipt")
        failed = json.loads(failure_file.read_bytes())
        reset = reset_time(failed)
        if any(failed.get(k) != v for k, v in expected.items()):
            raise RuntimeError(f"{prefix} belongs to different input")
        if reset is None:
            if failed.get("error_type") == "APIConnectionError" and failed.get("transport", "nonstreaming") == "nonstreaming":
                index += 1
                continue
            raise RuntimeError(f"{prefix} needs a separate recovery decision")
        remaining = (reset - datetime.now(timezone.utc)).total_seconds() + 5
        if remaining > 0:
            print(f"Waiting for Sakana's reset at {reset.isoformat()} before {stem}", flush=True)
        while remaining > 0:
            time.sleep(min(remaining, 30))
            remaining = (reset - datetime.now(timezone.utc)).total_seconds() + 5
        index += 1


def streamed_call(helper, history, sent):
    """Use the supplied helper's SDK, credentials, endpoint and options with SSE."""
    start = time.perf_counter()
    cap = helper.DEFAULT_MAX_OUTPUT_TOKENS
    with helper.OpenAI(base_url=helper.SAKANA_BASE_URL, api_key=helper.load_api_key(),
                       timeout=helper.DEFAULT_TIMEOUT_SECONDS, max_retries=0) as client:
        with client.responses.create(model=MODEL, input=history, stream=True,
                                     reasoning={"effort": helper.DEFAULT_EFFORT},
                                     max_output_tokens=cap) as events:
            event_path = sent.with_name(sent.name.replace("_attempt.json", "_stream.jsonl"))
            with event_path.open("x", encoding="utf-8") as audit:
                for event in events:
                    response = getattr(event, "response", None)
                    kind = getattr(event, "type", None)
                    if response is not None and kind in ("response.created", "response.completed",
                                                         "response.failed", "response.incomplete"):
                        audit.write(json.dumps({"utc": timestamp(), "event": kind,
                                                "response_id": response.id}) + "\n")
                        audit.flush()
                    if kind in ("response.completed", "response.failed", "response.incomplete"):
                        return response, time.perf_counter() - start, cap
    raise RuntimeError("Sakana stream ended without a terminal response")


def main():
    spec = importlib.util.spec_from_file_location("owe10_ask_fugu", HELPER)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    source = PACKET.read_bytes()
    packet = source.decode("utf-8").replace("\r\n", "\n")
    blocks = re.findall(r"(?ms)^~~~text\n(.*?)\n~~~$", packet.replace(chr(96)*3, "~~~"))
    numbers = re.findall(r"(?m)^## (\d+)\. ", packet)
    if len(blocks) != 11 or numbers != [str(i) for i in range(1, 11)]:
        raise ValueError("Expected a source card followed by prompts 1 through 10")
    common = {
        "packet_sha256": digest(source),
        "helper_sha256": digest(HELPER.read_bytes()),
        "endpoint": helper.SAKANA_BASE_URL + "/responses",
        "requested_model": MODEL,
        "effort": helper.DEFAULT_EFFORT,
    }
    history = []
    for turn, prompt in enumerate(blocks[1:], start=1):
        content = blocks[0] + "\n\n" + prompt if turn == 1 else prompt
        history.append({"role": "user", "content": content})
        history_bytes = json.dumps(history, ensure_ascii=False, separators=(",", ":")).encode()
        expected = dict(common, turn=turn, history_messages=len(history),
                        history_sha256=digest(history_bytes), prompt_sha256=digest(prompt.encode()))
        stem = f"turn_{turn:02}"
        receipt = RUN / (stem + "_receipt.json")
        reply = RUN / (stem + ".md")
        if receipt.exists():
            record = json.loads(receipt.read_bytes())
            reply_bytes = reply.read_bytes()
            if (any(record.get(k) != v for k, v in expected.items())
                    or record["status"] != "completed" or not reply_bytes.strip()
                    or digest(reply_bytes) != record["reply_sha256"]):
                raise RuntimeError(f"Saved turn {turn} failed history or response verification")
            history.append({"role": "assistant", "content": reply_bytes.decode()})
            continue

        if reply.exists():
            raise RuntimeError(f"Turn {turn} has response bytes without a receipt")
        sent, failure_file = next_attempt(stem, expected)
        helper.load_api_key()
        use_stream = turn >= 7
        started = dict(expected, started_utc=timestamp(),
                       transport="streaming" if use_stream else "nonstreaming")
        write_record(sent, started)
        print(f"Started turn {turn:02}/10 at {started['started_utc']}", flush=True)
        try:
            # With no system prompt the supplied helper passes this input directly
            # to responses.create. Sakana requires explicit role history.
            if use_stream:
                response, elapsed, cap = streamed_call(helper, history, sent)
            else:
                response, elapsed, cap = helper.call_fugu(history, model=MODEL, max_retries=0)
        except Exception as error:
            failure = dict(started, ended_utc=timestamp(), error_type=type(error).__name__,
                           http_status=getattr(error, "status_code", None),
                           request_id=getattr(error, "request_id", None),
                           cause_type=type(error.__cause__).__name__ if error.__cause__ else None)
            body = getattr(error, "body", None)
            if isinstance(body, dict):
                detail = body.get("error", body)
                if isinstance(detail, dict):
                    failure["provider_error_code"] = detail.get("code")
                    message = str(detail.get("message", ""))
                    for key_name in ("FUGU_API_KEY", "SAKANA_API_KEY"):
                        secret = os.environ.get(key_name)
                        if secret:
                            message = message.replace(secret, "[redacted]")
                    failure["provider_error_message"] = message[:700]
            write_record(failure_file, failure)
            if reset_time(failure) is not None:
                print(f"Window rejection saved for {turn:02}", flush=True)
                raise WindowRejected from None
            raise SystemExit(f"Stopped at turn {turn}: {failure['error_type']} (HTTP {failure['http_status']})")
        answer = response.output_text or ""
        reply_bytes = answer.encode("utf-8")
        write_new(reply, reply_bytes)
        record = dict(started, attempt_file=sent.name, ended_utc=timestamp(), elapsed_seconds=round(elapsed, 3),
                      max_output_tokens=cap, model=response.model, response_id=response.id,
                      status=response.status, usage=helper._to_serializable(response.usage),
                      reply_sha256=digest(reply_bytes))
        write_record(receipt, record)
        if not answer.strip() or response.status != "completed" or response.model not in (MODEL, "fugu-ultra"):
            raise SystemExit(f"Turn {turn} requires inspection: model={response.model} status={response.status}")
        history.append({"role": "assistant", "content": answer})
        print(f"Saved turn {turn:02}/10 after {elapsed:.1f}s", flush=True)


if __name__ == "__main__":
    while True:
        try:
            main()
            break
        except WindowRejected:
            continue

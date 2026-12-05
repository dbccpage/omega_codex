"""Run the specified MUB proof prompts through explicitly selected model seats."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

from anthropic import Anthropic, APIStatusError as AnthropicStatusError
from dotenv import dotenv_values
from openai import APIStatusError, OpenAI


ROOT = Path(__file__).resolve().parent
SEATS = {
    "astra": ("https://api.openai.com/v1", "OPENAI_API_KEY", "gpt-6.2-astra", "max"),
    "fugu": ("https://api.sakana.ai/v1", "FUGU_API_KEY", "fugu-ultra-v2.0", "xhigh"),
    "groq": ("https://api.groq.com/openai/v1", "GROQ_API_KEY",
             "openai/gpt-oss-120b", "low"),
    "deepseek": ("https://openrouter.ai/api/v1", "OPENROUTER_API_KEY",
                 "deepseek/deepseek-v4.1-flash-1017", None),
    "sonnet_router": ("https://openrouter.ai/api/v1", "OPENROUTER_API_KEY",
                      "anthropic/claude-sonnet-5.5", None),
    "sonnet": ("https://api.anthropic.com", "ANTHROPIC_API_KEY", "claude-sonnet-5-5", None),
    "kimi": ("https://integrate.api.nvidia.com/v1", "NVIDIA_API_KEY",
             "moonshotai/kimi-k3.1-pro", None),
    "nemotron": ("https://integrate.api.nvidia.com/v1", "NVIDIA_API_KEY",
                 "nvidia/nemotron-3-ultra-550b-a55b", None),
}
CHAT_SEATS = {"nemotron", "kimi", "deepseek", "sonnet_router", "groq"}


def canonical_json(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def request_for(seat, model, effort, prompt):
    if seat == "groq":
        return {"model": model, "messages": [{"role": "user", "content": prompt}],
                "reasoning_effort": effort, "max_completion_tokens": 8192, "stream": True}
    if seat == "sonnet":
        return {"model": model, "messages": [{"role": "user", "content": prompt}],
                "max_tokens": 10000}
    if seat in CHAT_SEATS:
        return {
            "model": model,
            "messages": [{"role": "user", "content": prompt}],
            "max_tokens": 8192 if seat == "nemotron" else 16384,
            "stream": True,
        }
    request = {"model": model, "input": prompt, "reasoning": {"effort": effort},
               "max_output_tokens": 24576 if seat == "astra" else 16384}
    request["background" if seat == "astra" else "stream"] = True
    return request


def responses(client, seat, request, receipt, save):
    if seat == "astra":
        response = client.responses.create(**request)
        receipt["response_id"] = response.id
        receipt["state"] = response.status
        save()
        while response.status in ("queued", "in_progress"):
            time.sleep(8)
            response = client.responses.retrieve(response.id)
    else:
        response = None
        with client.responses.create(**request) as stream:
            for event in stream:
                if event.type in ("response.completed", "response.incomplete", "response.failed"):
                    response = event.response
                elif event.type == "response.created":
                    receipt["response_id"] = event.response.id
                    receipt["state"] = event.response.status
                    save()
        if response is None:
            raise ValueError("Missing terminal event")
    receipt.update(response_id=response.id, returned_model=response.model, state=response.status,
                   usage=response.usage.model_dump() if response.usage else None)
    return response.output_text


def chat(client, request, receipt):
    parts = []
    finish = None
    with client.chat.completions.create(**request) as stream:
        for chunk in stream:
            receipt.update(response_id=chunk.id, returned_model=chunk.model)
            for choice in chunk.choices:
                parts.append(choice.delta.content or "")
                if choice.finish_reason is not None:
                    finish = choice.finish_reason
    receipt["state"] = "completed" if finish == "stop" else "incomplete"
    receipt["finish_reason"] = finish
    return "".join(parts)


def anthropic_message(endpoint, key, request, receipt):
    with Anthropic(api_key=key, base_url=endpoint, timeout=600, max_retries=0) as client:
        with client.messages.stream(**request) as stream:
            result = stream.get_final_message()
    receipt.update(response_id=result.id, returned_model=result.model,
                   state="completed" if result.stop_reason == "end_turn" else "incomplete",
                   finish_reason=result.stop_reason, usage=result.usage.model_dump())
    return "".join(block.text for block in result.content if block.type == "text")


def run(seat, prompt_id, run_dir, keys):
    endpoint, key_name, model, effort = SEATS[seat]
    prompt_file = ROOT / "prompts" / (prompt_id + ".md")
    prompt = prompt_file.read_bytes()
    request = request_for(seat, model, effort, prompt.decode("utf-8"))
    output = run_dir / f"{prompt_id}-{seat}"
    output.mkdir(parents=True, exist_ok=False)
    receipt = {
        "prompt": prompt_id, "provider": endpoint, "requested_model": model,
        "reasoning_effort": effort, "prompt_sha256": sha256(prompt).hexdigest(),
        "request_sha256": sha256(canonical_json(request)).hexdigest(),
        "started_utc": datetime.now(timezone.utc).isoformat(), "state": "starting",
    }

    def save():
        (output / "receipt.json").write_bytes(
            (json.dumps(receipt, ensure_ascii=False, indent=2) + "\n").encode()
        )

    save()
    print(f"{prompt_id} {seat}: requesting {model}", flush=True)
    try:
        api_key = keys.get(key_name)
        if not api_key:
            raise KeyError(key_name)
        if seat == "sonnet":
            answer = anthropic_message(endpoint, api_key, request, receipt)
        else:
            with OpenAI(api_key=api_key, base_url=endpoint, timeout=900, max_retries=0) as client:
                if seat in CHAT_SEATS:
                    answer = chat(client, request, receipt)
                else:
                    answer = responses(client, seat, request, receipt, save)
        if answer:
            raw = answer.encode("utf-8") + b"\n"
            (output / "answer.md").write_bytes(raw)
            receipt["answer_sha256"] = sha256(raw).hexdigest()
    except (APIStatusError, AnthropicStatusError) as exc:
        receipt.update(state="limited" if exc.status_code == 429 else "http_error",
                       http_status=exc.status_code, error_code=getattr(exc, "code", None),
                       retry_after=exc.response.headers.get("retry-after"))
    except (KeyError, ValueError) as exc:
        receipt.update(state="input_or_response_error", error_type=type(exc).__name__)
    except Exception as exc:
        receipt.update(state="transport_error", error_type=type(exc).__name__)
    receipt["finished_utc"] = datetime.now(timezone.utc).isoformat()
    save()
    print(f"{prompt_id} {seat}: {receipt['state']}", flush=True)
    return receipt["state"] == "completed" and "answer_sha256" in receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--env-file", type=Path, required=True)
    parser.add_argument("--run-dir", type=Path, required=True)
    parser.add_argument("jobs", nargs="+", help="seat:prompt_id")
    args = parser.parse_args()
    jobs = [tuple(job.split(":", 1)) for job in args.jobs]
    for job in jobs:
        if len(job) != 2 or job[0] not in SEATS or job[1] not in {
            p.stem for p in (ROOT / "prompts").glob("*.md")
        }:
            parser.error(f"unknown seat or prompt in {job}")
    if len(set(jobs)) != len(jobs):
        parser.error("a job was listed twice")
    keys = dotenv_values(args.env_file, interpolate=False)
    if not keys:
        parser.error("credential file is empty or unavailable")
    with ThreadPoolExecutor(max_workers=min(3, len(jobs))) as executor:
        futures = [executor.submit(run, seat, prompt, args.run_dir, keys) for seat, prompt in jobs]
        outcomes = [future.result() for future in futures]
    sys.exit(0 if all(outcomes) else 1)


if __name__ == "__main__":
    main()

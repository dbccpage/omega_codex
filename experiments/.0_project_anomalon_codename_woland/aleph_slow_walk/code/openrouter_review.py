"""One independent OpenRouter request per model. Only explicit record advances the queue."""
import hashlib
import json
import os
import re
import tempfile
from pathlib import Path
from urllib import error, request

ENDPOINT = "https://openrouter.ai/api/v1/chat/completions"


class NoRedirect(request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        return None


def settings(path, selected):
    from dotenv import dotenv_values

    config = dotenv_values(path, interpolate=False) if path.is_file() else {}

    def get(name, default=""):
        return (os.environ.get(name, config.get(name, default)) or "").strip()

    key = get("OPENROUTER_API_KEY")
    models = list(dict.fromkeys(m.strip() for m in get("OPENROUTER_MODELS").split(",") if m.strip()))
    if not key or not models:
        raise ValueError(f"Set OPENROUTER_API_KEY and OPENROUTER_MODELS in {path} or the environment.")
    if any(not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.:-]+", m) for m in models):
        raise ValueError("Use comma-separated OpenRouter IDs of the form provider/model.")
    if selected and selected not in models:
        raise ValueError("The selected model must be in OPENROUTER_MODELS.")
    limit = int(get("OPENROUTER_MAX_TOKENS", "12000"))
    if limit < 1:
        raise ValueError("OPENROUTER_MAX_TOKENS must be positive.")
    return key, [selected] if selected else models, limit


def completion(key, model, limit, system, packet):
    body = dict(model=model, messages=[
        dict(role="system", content=system),
        dict(role="user", content=packet),
    ], max_tokens=limit, response_format={"type": "json_object"},
        provider={"require_parameters": True})
    req = request.Request(ENDPOINT, data=json.dumps(body, ensure_ascii=False).encode(),
                          headers={"Authorization": "Bearer " + key, "Content-Type": "application/json"})
    try:
        with request.build_opener(NoRedirect()).open(req, timeout=300) as response:
            result = json.load(response)
    except error.HTTPError as exc:
        raise ValueError(f"OpenRouter HTTP {exc.code}. Check access, credits, model parameters and context size.") from None
    except (OSError, ValueError) as exc:
        raise ValueError(f"OpenRouter request failed ({type(exc).__name__}). Check usage before retrying.") from None
    if not isinstance(result, dict) or result.get("error") or not result.get("choices"):
        raise ValueError("OpenRouter returned no completion. Check provider availability and limits.")
    choice = result["choices"][0]
    if choice.get("finish_reason") != "stop":
        raise ValueError("Incomplete response. Check the model context and OPENROUTER_MAX_TOKENS.")
    content = choice["message"]["content"]
    if not isinstance(content, str):
        raise ValueError("Expected a JSON response.")
    return content, dict(requested=model, returned=result.get("model"),
                         request_id=result.get("id"), usage=result.get("usage"))


def save(path, data, *, exclusive=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, encoding="utf8", delete=False) as stream:
        json.dump(data, stream, indent=2, ensure_ascii=False)
        stream.write("\n")
    temporary = Path(stream.name)
    try:
        if exclusive:
            os.link(temporary, path)
        else:
            temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def draft_path(folder, model):
    return folder / (hashlib.sha256(model.encode()).hexdigest()[:16] + ".json")


def ask(folder, env_file, selected, system, packet, validate):
    key, models, limit = settings(env_file, selected)
    for model in models:
        path = draft_path(folder, model)
        if path.exists():
            card = json.loads(path.read_text(encoding="utf8"))
            validate(card)
            print(f"Reusing {model} draft at {path}")
            continue
        print(f"Requesting {model}", flush=True)
        content, receipt = completion(key, model, limit, system, packet)
        try:
            card = json.loads(content)
            validate(card)
        except (ValueError, AttributeError, TypeError, KeyError) as exc:
            invalid = path.with_suffix(".invalid.txt")
            save(invalid, dict(response=content, receipt=receipt))
            raise ValueError(f"Invalid {model} draft ({exc}). Review {invalid} before retrying.") from None
        card["_openrouter"] = receipt
        save(path, card)
        print(f"Draft saved at {path}")
        print(f"  {card['contribution'][:260]}")
        print(f"  {len(card['claims'])} claims, {len(card['gaps'])} gaps. Usage {receipt['usage']}")

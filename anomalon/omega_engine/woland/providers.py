"""Chat adapters for NVIDIA NIM, Gemini, OpenRouter, and Fugu.

The checked-in tier lists do not name Fugu. A caller can still pass a slot
list that names it. Weekly quota exhaustion is recorded once, then the next
id is tried, and Fugu is not called again in that router.

OpenRouter is refused unless the model id ends in ``:free`` and both listed
prices are the string ``"0"``. That decision uses a price table when one is
supplied, so a unit test does not open a socket.
"""

from __future__ import annotations

import ipaddress
import json
import socket
import urllib.error
import urllib.request
from dataclasses import dataclass, field
from pathlib import Path
from urllib.parse import quote, urlparse

# v001 does not rewrite these lists from a run. Fugu is absent while its
# weekly quota is closed. Reorder by hand between runs after reading a receipt.
STRONG_ENV_ORDER: tuple[tuple[str, str], ...] = (
    ("nvidia", "NVIDIA_MODEL_NEMOTRON_3_ULTRA_550B_A55B"),
    ("nvidia", "NVIDIA_MODEL_KIMI_K3_1_PRO"),
    ("nvidia", "NVIDIA_MODEL_MISTRAL_LARGE_4_1T_A52B"),
    ("gemini", "GEMINI_MODEL_STRONG"),
    ("openrouter", "OPENROUTER_MODEL_STRONG"),
)
OTHER_ENV_ORDER: tuple[tuple[str, str], ...] = (
    ("nvidia", "NVIDIA_MODEL_MINIMAX_M3_1_FLASH"),
    ("nvidia", "NVIDIA_MODEL_NEMOTRON_3_5_SUPER_VL_120B_A12B"),
    ("gemini", "GEMINI_MODEL_SMALL"),
    ("openrouter", "OPENROUTER_MODEL_SMALL"),
)

OPENROUTER_CHAT = "https://openrouter.ai/api/v1/chat/completions"
OPENROUTER_MODELS = "https://openrouter.ai/api/v1/models"
GEMINI_HOST = "https://generativelanguage.googleapis.com/v1beta/models"
MAX_HTTP_PER_CALL = 3


@dataclass
class HttpResult:
    status: int
    body: str


class TransportError(Exception):
    """A timeout or a connection failure after redaction."""


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def require_public_https(url: str) -> str:
    """Refuse a non-https URL, userinfo, or a literal private address.

    Hostnames stay allowed. ``NVIDIA_BASE_URL`` and ``FUGU_BASE_URL`` are
    operator settings, and the chat host is not taken from model text.
    """

    parsed = urlparse(url)
    if parsed.scheme != "https" or parsed.username or parsed.password:
        raise KeyError("chat url")
    host = parsed.hostname or ""
    if not host or host.lower() == "localhost":
        raise KeyError("chat url")
    try:
        address = ipaddress.ip_address(host)
    except ValueError:
        address = None
    if address is not None and (
        address.is_private
        or address.is_loopback
        or address.is_link_local
        or address.is_reserved
        or address.is_multicast
        or address.is_unspecified
    ):
        raise KeyError("chat url")
    return url


class UrllibTransport:
    """``urllib.request`` transport. Tests use a stand-in instead."""

    def __init__(self) -> None:
        self._opener = urllib.request.build_opener(_NoRedirect)

    def post(self, url: str, headers: dict[str, str], body: bytes, timeout: float) -> HttpResult:
        return self._open(url, headers, body, timeout, "POST")

    def get(self, url: str, headers: dict[str, str], timeout: float) -> HttpResult:
        return self._open(url, headers, None, timeout, "GET")

    def _open(
        self,
        url: str,
        headers: dict[str, str],
        body: bytes | None,
        timeout: float,
        method: str,
    ) -> HttpResult:
        require_public_https(url)
        request = urllib.request.Request(url, data=body, headers=headers, method=method)
        try:
            with self._opener.open(request, timeout=timeout) as response:
                payload = response.read().decode("utf-8", "replace")
                return HttpResult(getattr(response, "status", 200), payload)
        except urllib.error.HTTPError as exc:
            payload = exc.read().decode("utf-8", "replace")
            return HttpResult(exc.code, payload)
        except (urllib.error.URLError, TimeoutError, socket.timeout) as exc:
            raise TransportError("transport timeout or connection failure") from exc


@dataclass
class Attempt:
    provider: str
    requested: str
    returned: str | None = None
    text: str | None = None
    error: str | None = None
    skipped: bool = False

    def as_dict(self) -> dict[str, object]:
        return {
            "provider": self.provider,
            "requested": self.requested,
            "returned": self.returned,
            "text": self.text,
            "error": self.error,
            "skipped": self.skipped,
        }


@dataclass
class RouteResult:
    text: str | None
    requested: str | None
    returned: str | None
    refused: bool
    reason: str | None
    attempts: list[Attempt] = field(default_factory=list)
    http_calls: int = 0


def redact(text: str, secrets: list[str]) -> str:
    cleaned = text
    for secret in secrets:
        if secret:
            cleaned = cleaned.replace(secret, "[REDACTED]")
    return cleaned


def secrets_from_env(env: dict[str, str]) -> list[str]:
    found: list[str] = []
    for name, value in env.items():
        if value and (name.endswith("_API_KEY") or name.endswith("_KEY")):
            found.append(value)
    return found


def resolve_tier(env: dict[str, str], order: tuple[tuple[str, str], ...]) -> list[tuple[str, str]]:
    slots: list[tuple[str, str]] = []
    for provider, name in order:
        value = env.get(name, "").strip()
        if value:
            slots.append((provider, value))
    return slots


def openrouter_block(model_id: str, prices: tuple[object, object] | None) -> str | None:
    """Return a refusal reason, or None when the id may be called.

    ``prices`` is ``(prompt, completion)``. Both must be the string ``"0"``.
    A missing record refuses before a chat socket.
    """

    if not model_id.endswith(":free"):
        return "model id does not end in :free"
    if prices is None:
        return "openrouter price record missing"
    prompt_price, completion_price = prices
    if prompt_price != "0" or completion_price != "0":
        return "openrouter price is not the string 0"
    return None


def load_dotenv(path: Path) -> dict[str, str]:
    if not path.is_file():
        return {}
    env: dict[str, str] = {}
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        name, value = line.split("=", 1)
        name = name.strip()
        value = value.strip()
        if len(value) >= 2 and value[0] == value[-1] and value[0] in "\"'":
            value = value[1:-1]
        if name:
            env[name] = value
    return env


class Router:
    def __init__(
        self,
        env: dict[str, str],
        transport: object,
        prices: dict[str, tuple[object, object]] | None = None,
        timeout: float = 60.0,
    ) -> None:
        self.env = env
        self.transport = transport
        self.prices = prices
        self.timeout = timeout
        self.secrets = secrets_from_env(env)
        self.fugu_closed = False
        self.http_calls = 0
        self._model_prices: dict[str, tuple[object, object]] | None = None
        self.strong = resolve_tier(env, STRONG_ENV_ORDER)
        self.other = resolve_tier(env, OTHER_ENV_ORDER)

    def slots_for(self, tier: str) -> list[tuple[str, str]]:
        if tier == "tier_strong_free":
            return list(self.strong)
        if tier == "tier_other_family":
            return list(self.other)
        raise ValueError(f"unknown tier: {tier}")

    def call(
        self,
        tier: str,
        prompt: str,
        exclude_returned: set[str] | None = None,
        slots: list[tuple[str, str]] | None = None,
    ) -> RouteResult:
        chosen = list(slots) if slots is not None else self.slots_for(tier)
        excluded = exclude_returned or set()
        attempts: list[Attempt] = []
        http_used = 0
        if not chosen:
            return RouteResult(None, None, None, True, "tier list is empty", attempts, 0)
        for provider, model_id in chosen:
            if http_used >= MAX_HTTP_PER_CALL:
                break
            if provider == "fugu" and self.fugu_closed:
                attempts.append(
                    Attempt(provider, model_id, error="fugu quota already closed", skipped=True)
                )
                continue
            if model_id in excluded:
                attempts.append(
                    Attempt(
                        provider,
                        model_id,
                        error="returned model id matches the writer",
                        skipped=True,
                    )
                )
                continue
            if provider == "openrouter":
                reason = openrouter_block(model_id, self._prices_for(model_id))
                if reason:
                    attempts.append(Attempt(provider, model_id, error=self._redact(reason), skipped=True))
                    continue
            if provider == "fugu" and not self.env.get("FUGU_BASE_URL", "").strip():
                attempts.append(
                    Attempt(provider, model_id, error="fugu base url is unset", skipped=True)
                )
                continue
            if provider == "gemini" and "paid" in model_id.lower():
                attempts.append(
                    Attempt(provider, model_id, error="gemini model id is not a free id", skipped=True)
                )
                continue
            try:
                status, raw_body, returned, text = self._post_chat(provider, model_id, prompt)
            except TransportError as exc:
                http_used += 1
                self.http_calls += 1
                attempts.append(Attempt(provider, model_id, error=self._redact(str(exc))))
                continue
            except KeyError as exc:
                attempts.append(
                    Attempt(provider, model_id, error=self._redact(f"missing config: {exc}"), skipped=True)
                )
                continue
            http_used += 1
            self.http_calls += 1
            if provider == "fugu" and _fugu_quota(status, raw_body):
                self.fugu_closed = True
                attempts.append(
                    Attempt(
                        provider,
                        model_id,
                        error="fugu quota exhausted",
                        skipped=True,
                    )
                )
                continue
            if status == 429:
                attempts.append(Attempt(provider, model_id, error="http 429"))
                continue
            if status != 200 or text is None:
                attempts.append(
                    Attempt(provider, model_id, error=self._redact(f"http {status}: {raw_body[:500]}"))
                )
                continue
            if returned in excluded:
                attempts.append(
                    Attempt(
                        provider,
                        model_id,
                        returned=returned,
                        error="returned model id matches the writer",
                    )
                )
                continue
            attempts.append(Attempt(provider, model_id, returned=returned, text=text))
            return RouteResult(text, model_id, returned, False, None, attempts, http_used)
        reason = attempts[-1].error if attempts else "no model id accepted"
        return RouteResult(None, None, None, True, reason, attempts, http_used)

    def _redact(self, text: str) -> str:
        return redact(text, self.secrets)

    def _prices_for(self, model_id: str) -> tuple[object, object] | None:
        if self.prices is not None:
            return self.prices.get(model_id)
        if self._model_prices is None:
            self._model_prices = self._fetch_openrouter_prices()
        return self._model_prices.get(model_id)

    def _fetch_openrouter_prices(self) -> dict[str, tuple[object, object]]:
        key = self.env.get("OPENROUTER_API_KEY", "")
        headers = {"Authorization": f"Bearer {key}"}
        result = self.transport.get(OPENROUTER_MODELS, headers, self.timeout)
        if result.status != 200:
            return {}
        try:
            payload = json.loads(result.body)
        except json.JSONDecodeError:
            return {}
        found: dict[str, tuple[object, object]] = {}
        for row in payload.get("data", []):
            pricing = row.get("pricing") or {}
            model_id = row.get("id")
            if isinstance(model_id, str):
                found[model_id] = (pricing.get("prompt"), pricing.get("completion"))
        return found

    def _post_chat(self, provider: str, model_id: str, prompt: str) -> tuple[int, str, str | None, str | None]:
        if provider == "nvidia":
            url, headers, body = self._nvidia_request(model_id, prompt)
            parser = _parse_openai_chat
        elif provider == "openrouter":
            url, headers, body = self._openrouter_request(model_id, prompt)
            parser = _parse_openai_chat
        elif provider == "gemini":
            url, headers, body = self._gemini_request(model_id, prompt)
            parser = _parse_gemini
        elif provider == "fugu":
            url, headers, body = self._fugu_request(model_id, prompt)
            parser = _parse_openai_chat
        else:
            raise KeyError(provider)
        result = self.transport.post(url, headers, body, self.timeout)
        if result.status != 200:
            return result.status, result.body, None, None
        returned, text = parser(result.body, model_id)
        return result.status, result.body, returned, text

    def _nvidia_request(self, model_id: str, prompt: str) -> tuple[str, dict[str, str], bytes]:
        base = self.env.get("NVIDIA_BASE_URL", "").strip().rstrip("/")
        if not base:
            raise KeyError("NVIDIA_BASE_URL")
        key = self.env.get("NVIDIA_API_KEY", "")
        if not key:
            raise KeyError("NVIDIA_API_KEY")
        url = f"{base}/chat/completions"
        headers = {"Authorization": f"Bearer {key}", "Content-Type": "application/json"}
        body = json.dumps(
            {"model": model_id, "messages": [{"role": "user", "content": prompt}]}
        ).encode("utf-8")
        return url, headers, body

    def _openrouter_request(self, model_id: str, prompt: str) -> tuple[str, dict[str, str], bytes]:
        key = self.env.get("OPENROUTER_API_KEY", "")
        if not key:
            raise KeyError("OPENROUTER_API_KEY")
        headers = {"Authorization": f"Bearer {key}", "Content-Type": "application/json"}
        body = json.dumps(
            {"model": model_id, "messages": [{"role": "user", "content": prompt}]}
        ).encode("utf-8")
        return OPENROUTER_CHAT, headers, body

    def _gemini_request(self, model_id: str, prompt: str) -> tuple[str, dict[str, str], bytes]:
        key = self.env.get("GEMINI_API_KEY", "")
        if not key:
            raise KeyError("GEMINI_API_KEY")
        url = f"{GEMINI_HOST}/{quote(model_id, safe='')}:generateContent"
        if key in url:
            raise KeyError("GEMINI_API_KEY")
        headers = {"x-goog-api-key": key, "Content-Type": "application/json"}
        body = json.dumps(
            {"contents": [{"role": "user", "parts": [{"text": prompt}]}]}
        ).encode("utf-8")
        return url, headers, body

    def _fugu_request(self, model_id: str, prompt: str) -> tuple[str, dict[str, str], bytes]:
        base = self.env.get("FUGU_BASE_URL", "").strip().rstrip("/")
        if not base:
            raise KeyError("FUGU_BASE_URL")
        key = self.env.get("FUGU_API_KEY", "")
        if not key:
            raise KeyError("FUGU_API_KEY")
        url = f"{base}/chat/completions"
        headers = {"Authorization": f"Bearer {key}", "Content-Type": "application/json"}
        body = json.dumps(
            {"model": model_id, "messages": [{"role": "user", "content": prompt}]}
        ).encode("utf-8")
        return url, headers, body


def _fugu_quota(status: int, body: str) -> bool:
    if status == 200:
        return False
    lowered = body.lower()
    return status in (402, 429) or "quota" in lowered or "weekly" in lowered


def _parse_openai_chat(body: str, requested: str) -> tuple[str, str]:
    payload = json.loads(body)
    returned = payload.get("model") or requested
    text = payload["choices"][0]["message"]["content"]
    if not isinstance(returned, str) or not isinstance(text, str):
        raise ValueError("chat response missing model text")
    return returned, text


def _parse_gemini(body: str, requested: str) -> tuple[str, str]:
    payload = json.loads(body)
    returned = payload.get("modelVersion") or requested
    text = payload["candidates"][0]["content"]["parts"][0]["text"]
    if not isinstance(returned, str) or not isinstance(text, str):
        raise ValueError("gemini response missing model text")
    return returned, text

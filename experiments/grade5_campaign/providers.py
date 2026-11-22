"""Provider bindings. A POST is attempted once per durable attempt."""

import email.utils
import json
import math
import os
import re
import time
from dataclasses import dataclass
from datetime import datetime
from urllib.error import HTTPError
from urllib.request import HTTPRedirectHandler, Request, build_opener


@dataclass(frozen=True)
class Route:
    name: str
    host: str
    model: str
    effort: str
    input_rate: int
    output_rate: int


# Standard, short-context USD per million tokens. No tools or Priority.
# https://developers.openai.com/api/docs/pricing (cache writes have their own rate)
# https://developers.openai.com/api/docs/models
# https://console.sakana.ai/pricing (additional orchestration usage applies)
ROUTES = {
    "astra": Route("astra", "api.openai.com", "gpt-6.2-astra", "xhigh", 8, 40),
    "sol": Route("sol", "api.openai.com", "gpt-6.2-sol", "xhigh", 2, 10),
    "fugu": Route("fugu", "api.sakana.ai", "fugu-ultra-v2.0", "xhigh", 5, 30),
}


def credentials(files):
    names = {"OPENAI_API_KEY", "SAKANA_API_KEY", "FUGU_API_KEY"}
    values = {k: os.environ[k] for k in names if os.environ.get(k)}
    for path in files:
        if not path.is_file():
            continue
        for line in path.read_text().splitlines():
            match = re.fullmatch(r"\s*(?:export\s+)?(\w+)\s*=\s*(.*?)\s*", line)
            if not match or match[1] not in names or match[1] in values:
                continue
            raw = match[2]
            if raw.startswith(("'", '"')):
                quoted = re.fullmatch(r"""(['"])(.*?)\1\s*(?:#.*)?""", raw)
                if not quoted:
                    continue
                raw = quoted[2]
            else:
                raw = re.split(r"\s+#", raw, 1)[0].strip()
            if raw and raw.isascii() and all(32 < ord(c) < 127 for c in raw):
                values[match[1]] = raw
    sakana = values.get("FUGU_API_KEY") or values.get("SAKANA_API_KEY")
    return {
        "fugu": sakana,
        "astra": values.get("OPENAI_API_KEY"),
        "sol": values.get("OPENAI_API_KEY"),
    }


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, *_args):
        return None


def transport(
    route, key, method, path, body=None, *, on_response_id=None, on_chunk=None
):
    # Default ProxyHandler honors HTTPS_PROXY / NO_PROXY. HTTPS uses a CONNECT
    # tunnel and certificate validation. Never replay a POST on redirect.
    opener = build_opener(NoRedirect())
    request = Request(
        "https://" + route.host + path,
        data=body,
        method=method,
        headers={"Authorization": "Bearer " + key, "Content-Type": "application/json"},
    )
    try:
        response = opener.open(request, timeout=600)
    except HTTPError as error:
        response = error
    with response:
        if (
            response.status == 200
            and method == "POST"
            and route.name == "fugu"
            and json.loads(body).get("stream")
        ):
            from .fugu_stream import read_response

            if on_response_id is None:
                raise OSError("streamed generation requires a durable response-ID sink")
            raw = read_response(response, on_response_id, on_chunk)
            return (
                response.status,
                {k.lower(): v for k, v in response.headers.items()},
                raw,
            )
        return (
            response.status,
            {k.lower(): v for k, v in response.headers.items()},
            response.read(),
        )


def matches_model(route, actual):
    if actual == route.model:
        return True
    if route.name == "fugu" or not isinstance(actual, str):
        return False
    return bool(re.fullmatch(re.escape(route.model) + r"-\d{4}-\d{2}-\d{2}", actual))


def retry_after(headers, raw, now=None):
    now = time.time() if now is None else now
    value = headers.get("retry-after", "")
    try:
        seconds = float(value)
        if math.isfinite(seconds) and seconds >= 0:
            return now + max(1, seconds)
    except ValueError:
        pass
    try:
        when = email.utils.parsedate_to_datetime(value)
        return max(now + 1, when.timestamp())
    except (ValueError, TypeError, OverflowError):
        pass
    # Sakana's subscription-window errors can carry the absolute UTC reset.
    match = re.search(rb"Try again after (\d{4}-\d\d-\d\dT[\d:.]+(?:Z|\+00:00))", raw)
    if match:
        try:
            return max(
                now + 1,
                datetime.fromisoformat(match[1].decode()).timestamp() + 5,
            )
        except ValueError:
            pass
    return now + 60


def model_catalog(route, key):
    status, _, raw = transport(route, key, "GET", "/v1/models")
    if status != 200:
        return set()
    return {m["id"] for m in json.loads(raw)["data"]}


def reserve_micro_usd(route, wire, max_output):
    # UTF-8 bytes dominate byte-pair tokens. Generous overhead for model
    # framing on this one-message request. Output cap includes reasoning.
    input_upper_bound = len(wire) + 1024
    if input_upper_bound > 100000:
        raise ValueError("packet exceeds the short-context reservation limit")
    if route.name == "fugu":
        # Fugu orchestration is separately billed. This is only a visible-work estimate.
        return input_upper_bound * route.input_rate + max_output * route.output_rate
    return (
        input_upper_bound * route.input_rate * 5 + 1
    ) // 2 + max_output * route.output_rate


def measured_micro_usd(route, usage):
    if not isinstance(usage, dict):
        return None
    ins, outs = usage.get("input_tokens"), usage.get("output_tokens")
    if any(type(v) is not int or v < 0 for v in (ins, outs)):
        return None
    if route.name != "fugu":
        # 30m writes are 1.25x, 12h writes are 2.5x, cache reads are 0.05x.
        # Write/read counts are disjoint subsets of total input tokens.
        details = usage.get("input_tokens_details")
        if not isinstance(details, dict) or "cache_write_tokens" not in details:
            return (ins * route.input_rate * 5 + 1) // 2 + outs * route.output_rate
        read = details.get("cached_tokens", 0)
        writes = details["cache_write_tokens"]
        if (
            any(type(v) is not int or v < 0 for v in (read, writes))
            or read + writes > ins
        ):
            return None
        split = details.get("cache_write_tokens_details")
        early, late = 0, writes
        if split is not None:
            if not isinstance(split, dict):
                return None
            early, late = split.get("ttl_30m_tokens"), split.get("ttl_12h_tokens")
            if (
                any(type(v) is not int or v < 0 for v in (early, late))
                or early + late != writes
            ):
                return None
        units = 20 * (ins - read - writes) + read + 25 * early + 50 * late
        return (units * route.input_rate + 19) // 20 + outs * route.output_rate
    if route.name == "fugu":
        inputs = usage.get("input_tokens_details")
        outputs = usage.get("output_tokens_details")
        if not isinstance(inputs, dict) or not isinstance(outputs, dict):
            return None
        extra = (
            inputs.get("orchestration_input_tokens"),
            outputs.get("orchestration_output_tokens"),
        )
        if any(type(v) is not int or v < 0 for v in extra):
            return None
        ins += extra[0]
        outs += extra[1]
    return ins * route.input_rate + outs * route.output_rate

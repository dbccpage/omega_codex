"""Action-set v2 transport to the canonical Rust owner. No Python solver fallback."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
from pathlib import Path

from omega_engine_applications.wdp_products.kernel.contracts import CheckReceipt, TypedRefusal


def decode_reply(text):
    def unique(items):
        out = {}
        for k, v in items:
            if k in out:
                raise ValueError("duplicate native reply field")
            out[k] = v
        return out

    def invalid(value):
        raise ValueError("nonfinite native value: " + value)

    result = json.loads(text, object_pairs_hook=unique, parse_constant=invalid)
    if type(result) is not dict:
        raise ValueError("native reply must be an object")
    return result


def digest(value):
    return hashlib.sha256(
        json.dumps(
            value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False
        ).encode()
    ).hexdigest()


class NativeActionHost:
    def __init__(self, binary=None, timeout=10):
        root = Path(__file__).resolve().parents[3]
        self.owner = root / "omega_engine/crates_rs/omega_wdp/src/action_observation.rs"
        self.host = root / "omega_engine/crates_rs/omega_wdp_action_host/src/main.rs"
        self.binary = Path(
            binary
            or os.environ.get(
                "OMEGA_WDP_ACTION_HOST",
                str(
                    Path(os.environ.get("CARGO_TARGET_DIR", str(self.host.parents[2] / "target")))
                    / "debug"
                    / ("omega_wdp_action_host.exe" if os.name == "nt" else "omega_wdp_action_host")
                ),
            )
        )
        self.timeout = timeout

    def invoke(self, action, request, certificate=None):
        try:
            if not self.binary.is_file():
                raise OSError("native action host is not built")
            payload = json.dumps(
                {"action": action, "request": request, "certificate": certificate}, allow_nan=False
            )
            if len(payload.encode()) > 2_000_000:
                raise ValueError("input cap")
            run = subprocess.run(
                [str(self.binary)],
                input=payload,
                text=True,
                encoding="utf-8",
                capture_output=True,
                timeout=self.timeout,
            )
            try:
                result = decode_reply(run.stdout)
            except ValueError as e:
                return TypedRefusal(code="native_protocol_error", reason=str(e))
            for key, path in (
                ("owner_source_sha256", self.owner),
                ("host_source_sha256", self.host),
            ):
                if result.get(key) != hashlib.sha256(path.read_bytes()).hexdigest():
                    return TypedRefusal(
                        code="native_source_mismatch",
                        reason="rebuild the native action host from current source",
                    )
            if run.returncode or "refusal" in result:
                return TypedRefusal(
                    code="native_refusal",
                    reason=str(result.get("refusal", "native execution failed")),
                )
            return result
        except subprocess.TimeoutExpired:
            return TypedRefusal(
                code="compute_exhausted", reason="native process timeout; no impossibility claim"
            )
        except (OSError, ValueError, TypeError) as e:
            return TypedRefusal(code="execution_unavailable", reason=str(e))

    def check(self, request, certificate):
        reply = self.invoke("check", request, certificate)
        if isinstance(reply, TypedRefusal):
            return reply
        if reply.get("accepted") is not True or reply.get("authority_effect") != "None":
            return TypedRefusal(code="invalid_certificate", reason="native checker did not accept")
        try:
            if (
                reply.get("request_sha256") != digest(request)
                or reply.get("certificate_sha256") != digest(certificate)
                or type(reply.get("initial_stalled")) is not bool
            ):
                raise ValueError("native check reply does not bind the submitted artifacts")
            value = certificate["rows"][-1]["value"]
            return CheckReceipt(
                accepted=True,
                model_digest=digest(request),
                certificate_digest=digest(certificate),
                claim="LOSS" if value is None else "WIN_OPTIMAL",
                initial_value=None if value is None else str(value),
                initial_stalled=reply["initial_stalled"] if value is None else None,
            )
        except (KeyError, IndexError, TypeError, ValueError) as e:
            return TypedRefusal(code="native_protocol_error", reason=str(e))

    def plan_and_verify(self, request):
        reply = self.invoke("solve", request)
        if isinstance(reply, TypedRefusal):
            return reply
        certificate = reply.get("certificate")
        if not isinstance(certificate, dict):
            return TypedRefusal(code="invalid_certificate", reason="missing certificate")
        checked = self.check(request, certificate)
        if isinstance(checked, TypedRefusal):
            return checked
        # Reuse the engine custody issuer; its receipt does not grant action authority.
        from omega_engine_applications.wdp_products.kernel.adapter import WdpReceiptIssuer

        issuer = WdpReceiptIssuer("institution-witness-decision/v2")
        receipt = issuer.issue("action_observation", request, certificate, ("WDP-ACTION-OPTIMUM",))
        if isinstance(receipt, TypedRefusal):
            return receipt
        return {
            "certificate": certificate,
            "check": checked.model_dump(),
            "receipt": receipt.model_dump(),
            "owner_source_sha256": reply["owner_source_sha256"],
            "host_source_sha256": reply["host_source_sha256"],
            "authority_effect": "None",
        }

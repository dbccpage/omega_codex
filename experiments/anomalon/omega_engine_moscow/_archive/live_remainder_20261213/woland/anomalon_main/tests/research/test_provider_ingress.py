"""The provider prompt and reply ceilings, and the order they fire in.

Seed defect 3 of the adversarial campaign: `CandidateRequest.estimated_payload_bytes()`
measured a combined prompt and enforced nothing. The measurement was real and
went nowhere -- it priced the request rather than bounding it.

Two properties beyond "it refuses", both of which the campaign asks for by name:
no budget is charged and no provider is dispatched.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from array import array

import pytest

from omega_engine_governance.domain.ingress.limits import (
    MAX_PROVIDER_PROMPT_BYTES,
    MAX_PROVIDER_REPLY_BYTES,
    REFUSAL_PROVIDER_PROMPT_TOO_LARGE,
    REFUSAL_PROVIDER_REPLY_TOO_LARGE,
    REFUSAL_TEXT_INVALID_UTF8,
)
from omega_engine_woland.domain.providers.types import (
    BudgetExceeded,
    CandidateRequest,
    PromptInvalidUtf8,
    PromptTooLarge,
    Provider,
    ReplyTooLarge,
    check_reply_bytes,
)
from omega_engine_woland.infrastructure.providers.gateway import (
    OearsLlmGateway,
)

HALF = MAX_PROVIDER_PROMPT_BYTES // 2


def _raw_reply(content: str = "ok", **extra) -> bytes:
    payload = {
        "choices": [{"message": {"content": content}}],
        "model": "fixture-model",
        "usage": {"prompt_tokens": 1, "completion_tokens": 1},
        **extra,
    }
    return json.dumps(payload, separators=(",", ":")).encode("utf-8")


def _raw_reply_at_size(size: int) -> bytes:
    body = _raw_reply()
    assert len(body) < size
    # JSON admits leading whitespace.  This is intentional: a content-only
    # ceiling sees two bytes while the wire body reaches the requested size.
    return b" " * (size - len(body)) + body


class TestTheCombinedPromptIsWhatIsBounded:
    def test_a_prompt_at_the_ceiling_is_admitted(self) -> None:
        CandidateRequest(system="s" * HALF, user="u" * HALF).check_payload_ceiling()

    def test_one_byte_over_is_refused(self) -> None:
        request = CandidateRequest(system="s" * HALF, user="u" * (HALF + 1))
        with pytest.raises(PromptTooLarge) as caught:
            request.check_payload_ceiling()
        assert caught.value.receipt.refusal_code == REFUSAL_PROVIDER_PROMPT_TOO_LARGE

    def test_two_admissible_halves_are_not_an_admissible_whole(self) -> None:
        """The decisive case for a *combined* ceiling.

        Each field alone is under 64 KiB; together they are not. Checking the
        fields separately would admit this, and the provider receives them
        concatenated.
        """
        request = CandidateRequest(
            system="s" * (MAX_PROVIDER_PROMPT_BYTES - 10),
            user="u" * (MAX_PROVIDER_PROMPT_BYTES - 10),
        )
        with pytest.raises(PromptTooLarge):
            request.check_payload_ceiling()

    def test_the_ceiling_counts_bytes_not_characters(self) -> None:
        value = "\U0001f4a3" * (MAX_PROVIDER_PROMPT_BYTES // 4 + 1)
        assert len(value) < MAX_PROVIDER_PROMPT_BYTES
        with pytest.raises(PromptTooLarge):
            CandidateRequest(system="", user=value).check_payload_ceiling()

    def test_refusing_does_not_encode_the_whole_payload(self) -> None:
        """Bounded work, asserted through the receipt.

        `observed_bytes` is capped at ``limit + 1`` by construction, so a
        receipt reporting the real size would mean the implementation had
        measured the whole bomb to produce it.
        """
        request = CandidateRequest(system="", user="u" * 20_000_000)
        with pytest.raises(PromptTooLarge) as caught:
            request.check_payload_ceiling()
        assert caught.value.receipt.observed_bytes == MAX_PROVIDER_PROMPT_BYTES + 1
        assert caught.value.receipt.observed_truncated is True

    def test_no_payload_text_reaches_the_refusal(self) -> None:
        marker = "CANARY-PROMPT-SECRET"
        request = CandidateRequest(system=marker, user="u" * MAX_PROVIDER_PROMPT_BYTES)
        with pytest.raises(PromptTooLarge) as caught:
            request.check_payload_ceiling()
        assert marker not in str(caught.value)
        assert marker not in repr(caught.value.receipt.to_dict())


class TestNothingIsChargedAndNothingIsDispatched:
    def _spying_gateway(self, calls: list[str]) -> OearsLlmGateway:
        def transport(provider, model, request):
            calls.append("transport")
            raise AssertionError("a refused request reached the provider")

        gateway = OearsLlmGateway.builtin(transport=transport)
        original_charge = gateway.policy.budget.reserve

        def charge(identity, quote):
            calls.append("charge")
            return original_charge(identity, quote)

        gateway.policy.budget.reserve = charge
        return gateway

    def test_an_oversize_prompt_charges_no_budget_and_calls_no_provider(self) -> None:
        calls: list[str] = []
        gateway = self._spying_gateway(calls)
        request = CandidateRequest(
            system="", user="u" * (MAX_PROVIDER_PROMPT_BYTES + 1)
        )

        with pytest.raises(PromptTooLarge):
            gateway.complete(request, provider=Provider.FIXTURE)

        assert calls == [], f"a refused request reached: {calls}"

    def test_invalid_utf8_prompt_charges_no_budget_and_calls_no_provider(self) -> None:
        calls: list[str] = []
        gateway = self._spying_gateway(calls)

        with pytest.raises(PromptInvalidUtf8) as caught:
            gateway.complete(CandidateRequest(system="safe", user="\ud800"))

        assert calls == [], f"an invalid prompt reached: {calls}"
        assert caught.value.receipt.refusal_code == REFUSAL_TEXT_INVALID_UTF8

    def test_the_spies_fire_on_an_admissible_prompt(self) -> None:
        """Negative control for the assertion above.

        Without this, `calls == []` would also hold if the spies were wired to
        methods the gateway never uses.
        """
        calls: list[str] = []
        gateway = self._spying_gateway(calls)

        with pytest.raises(AssertionError, match="reached the provider"):
            gateway.complete(CandidateRequest(system="s", user="u"))

        assert calls == ["charge", "transport"]

    def test_size_is_refused_even_when_the_model_is_also_disallowed(self) -> None:
        """The ceiling does not depend on an unrelated policy running first.

        A request that is both oversize and off the allowlist must refuse on
        size. Otherwise the guard's behaviour is a function of check ordering
        that nobody wrote down, and a later reordering silently un-tests it.
        """
        gateway = OearsLlmGateway.builtin()
        request = CandidateRequest(
            system="", user="u" * (MAX_PROVIDER_PROMPT_BYTES + 1)
        )
        with pytest.raises(PromptTooLarge):
            gateway.admit(Provider.FIXTURE, "no-such-model-anywhere", request)

    def test_prompt_refusal_is_not_a_budget_refusal(self) -> None:
        # Shared terminals are not evidence that the intended guard fired: the
        # campaign says so, and `PromptTooLarge` is a separate type for it.
        assert not issubclass(PromptTooLarge, BudgetExceeded)
        assert not issubclass(BudgetExceeded, PromptTooLarge)


class TestTheReplyCeiling:
    def test_typed_memoryview_is_measured_and_hashed_as_octets(self) -> None:
        words = array("I", [0]) * ((MAX_PROVIDER_REPLY_BYTES // 4) + 1)
        raw = memoryview(words)

        with pytest.raises(ReplyTooLarge) as caught:
            check_reply_bytes(raw)

        prefix = raw.cast("B")[: MAX_PROVIDER_REPLY_BYTES + 1]
        receipt = caught.value.receipt
        assert receipt.observed_bytes == MAX_PROVIDER_REPLY_BYTES + 1
        assert receipt.observed_prefix_sha256 == hashlib.sha256(prefix).hexdigest()

    def test_an_oversize_reply_is_refused(self) -> None:
        def transport(provider, model, request):
            return _raw_reply_at_size(MAX_PROVIDER_REPLY_BYTES + 1)

        gateway = OearsLlmGateway.builtin(transport=transport)
        with pytest.raises(ReplyTooLarge) as caught:
            gateway.complete(CandidateRequest(system="s", user="u"))
        assert caught.value.receipt.refusal_code == REFUSAL_PROVIDER_REPLY_TOO_LARGE

    def test_a_reply_at_the_ceiling_is_admitted(self) -> None:
        def transport(provider, model, request):
            return _raw_reply_at_size(MAX_PROVIDER_REPLY_BYTES)

        gateway = OearsLlmGateway.builtin(transport=transport)
        candidate, _ = gateway.complete(CandidateRequest(system="s", user="u"))
        assert candidate.content == "ok"

    def test_a_reply_one_byte_below_the_ceiling_is_admitted(self) -> None:
        gateway = OearsLlmGateway.builtin(
            transport=lambda *_: _raw_reply_at_size(MAX_PROVIDER_REPLY_BYTES - 1)
        )
        candidate, _ = gateway.complete(CandidateRequest(system="s", user="u"))
        assert candidate.content == "ok"

    def test_oversize_metadata_cannot_hide_behind_a_small_content_field(self) -> None:
        raw = _raw_reply("ok", metadata="m" * MAX_PROVIDER_REPLY_BYTES)
        gateway = OearsLlmGateway.builtin(transport=lambda *_: raw)

        with pytest.raises(ReplyTooLarge):
            gateway.complete(CandidateRequest(system="s", user="u"))

    def test_a_predecoded_mapping_is_not_accepted_as_raw_provider_evidence(
        self,
    ) -> None:
        gateway = OearsLlmGateway.builtin(transport=lambda *_: {"choices": []})
        with pytest.raises(TypeError, match="exact response bytes"):
            gateway.complete(CandidateRequest(system="s", user="u"))

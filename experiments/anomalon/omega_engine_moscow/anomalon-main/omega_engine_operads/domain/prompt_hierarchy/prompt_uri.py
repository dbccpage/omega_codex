"""Prompt Hierarchy URI Address Value Object.

AuthorityEffect: None.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

# Canonical prompt URI regex: prompt://<domain>/<subdomain>/<task>/<stage>/<prompt_id>[/<subprompt_id>]
PROMPT_URI_PATTERN = re.compile(
    r"^prompt://(?P<domain>[a-z0-9_-]+)/(?P<subdomain>[a-z0-9_-]+)/(?P<task>[a-z0-9_-]+)/(?P<stage>[a-z0-9_-]+)/(?P<prompt_id>[A-Za-z0-9_-]+)(?:/(?P<subprompt_id>[A-Za-z0-9_-]+))?$"
)


@dataclass(frozen=True)
class PromptUri:
    """Strongly-typed, canonical prompt address URI."""

    raw_uri: str
    domain: str
    subdomain: str
    task: str
    stage: str
    prompt_id: str
    subprompt_id: str | None = None

    def __post_init__(self) -> None:
        """PH-URI-01: raw spelling and validated address components agree."""
        if type(self.raw_uri) is not str:
            raise ValueError("Invalid prompt URI format: URI must be text")
        match = PROMPT_URI_PATTERN.fullmatch(self.raw_uri)
        if match is None or any(
            getattr(self, name) != value for name, value in match.groupdict().items()
        ):
            raise ValueError("Invalid prompt URI format: inconsistent address components")

    @classmethod
    def parse(cls, uri_str: str) -> PromptUri:
        match = PROMPT_URI_PATTERN.fullmatch(uri_str) if type(uri_str) is str else None
        if not match:
            raise ValueError(
                f"Invalid prompt URI format: {uri_str!r}. "
                "Expected: prompt://<domain>/<subdomain>/<task>/<stage>/<prompt_id>[/<subprompt_id>]"
            )
        gd = match.groupdict()
        return cls(
            raw_uri=uri_str,
            domain=gd["domain"],
            subdomain=gd["subdomain"],
            task=gd["task"],
            stage=gd["stage"],
            prompt_id=gd["prompt_id"],
            subprompt_id=gd.get("subprompt_id"),
        )

    def ancestor_uris(self) -> tuple[str, ...]:
        """Return the sequence of hierarchical ancestor prefixes from root to leaf."""
        chain = [
            f"prompt://{self.domain}",
            f"prompt://{self.domain}/{self.subdomain}",
            f"prompt://{self.domain}/{self.subdomain}/{self.task}",
            f"prompt://{self.domain}/{self.subdomain}/{self.task}/{self.stage}",
            f"prompt://{self.domain}/{self.subdomain}/{self.task}/{self.stage}/{self.prompt_id}",
        ]
        if self.subprompt_id:
            chain.append(self.raw_uri)
        return tuple(chain)

    def __str__(self) -> str:
        return self.raw_uri


__all__ = ["PROMPT_URI_PATTERN", "PromptUri"]

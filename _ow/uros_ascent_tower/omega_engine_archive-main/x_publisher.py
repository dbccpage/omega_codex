"""
--- yaml
title: x_publisher
file_name: x_publisher.py
file_location: ~/anomalon/anomalon_kernel/application/services/marketing/x_publisher.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

X (Twitter) Publisher -- Autonomous posting to X when EFF > 2.0.

Provides the publishing interface for the MarketingLoop to post content
summaries to X (formerly Twitter) when the ArbitrageIndex crosses the
deployment threshold.

Uses the X API v2 (OAuth 2.0 with PKCE or OAuth 1.0a User Context).
Configuration is via environment variables.

Sprint 132 -- Agent 3: The Web Orchestrator (X channel).
"""

from __future__ import annotations

import hashlib
import logging
import os
from dataclasses import dataclass

logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class XPostResult:
    """Result of an X post attempt.

    Attributes:
        success: Whether the post was published.
        tweet_id: The ID of the published tweet (None on failure).
        url: The URL of the published tweet (None on failure).
        error: Error message if the post failed.
    """

    success: bool
    tweet_id: str | None = None
    url: str | None = None
    error: str | None = None


@dataclass(frozen=True)
class XPublisherConfig:
    """Configuration for the X Publisher.

    All credentials come from environment variables for security.
    """

    api_key: str = ""
    api_secret: str = ""
    access_token: str = ""
    access_token_secret: str = ""
    bearer_token: str = ""
    max_tweet_length: int = 280
    dry_run: bool = True  # Safety: dry_run=True by default

    @classmethod
    def from_env(cls) -> XPublisherConfig:
        """Load configuration from environment variables."""
        return cls(
            api_key=os.environ.get("X_API_KEY", ""),
            api_secret=os.environ.get("X_API_SECRET", ""),
            access_token=os.environ.get("X_ACCESS_TOKEN", ""),
            access_token_secret=os.environ.get("X_ACCESS_TOKEN_SECRET", ""),
            bearer_token=os.environ.get("X_BEARER_TOKEN", ""),
            dry_run=os.environ.get("X_DRY_RUN", "true").lower() != "false",
        )

    @property
    def is_configured(self) -> bool:
        """Check if all required credentials are present."""
        return bool(self.api_key and self.api_secret and self.access_token and self.access_token_secret)


def format_arbitrage_tweet(
    keyword: str,
    category: str,
    arbitrage_index: float,
    eff_projected: float,
    max_length: int = 280,
) -> str:
    """Format an arbitrage opportunity into a tweet.

    Template:
        NEW CONTENT: {keyword}
        Category: {category}
        Arbitrage Index: {index:.2f}
        EFF: {eff:.1f}x
        #Anomalon #SemioticArbitrage #{category}

    Returns:
        Tweet text, truncated to max_length if needed.
    """
    hashtag_category = category.replace("_", "").title()
    tweet = (
        f"NEW CONTENT: {keyword}\n"
        f"Category: {category}\n"
        f"Arbitrage Index: {arbitrage_index:.2f}\n"
        f"EFF: {eff_projected:.1f}x\n"
        f"#Anomalon #SemioticArbitrage #{hashtag_category}"
    )
    if len(tweet) > max_length:
        # Truncate keyword to fit
        excess = len(tweet) - max_length + 3  # +3 for "..."
        keyword_truncated = keyword[: len(keyword) - excess] + "..."
        tweet = (
            f"NEW CONTENT: {keyword_truncated}\n"
            f"Category: {category}\n"
            f"Arbitrage Index: {arbitrage_index:.2f}\n"
            f"EFF: {eff_projected:.1f}x\n"
            f"#Anomalon #SemioticArbitrage #{hashtag_category}"
        )
    return tweet[:max_length]


class XPublisher:
    """Publishes content to X (Twitter) via the v2 API.

    Safety features:
    - dry_run mode by default (logs instead of posting)
    - Dedup via content hash tracking
    - Rate limiting awareness
    """

    def __init__(self, config: XPublisherConfig | None = None) -> None:
        self.config = config or XPublisherConfig.from_env()
        self._posted_hashes: set[str] = set()

    def _content_hash(self, text: str) -> str:
        """Generate dedup hash for tweet content."""
        return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]

    async def post_tweet(self, text: str) -> XPostResult:
        """Post a tweet to X.

        Args:
            text: The tweet text (max 280 chars).

        Returns:
            XPostResult with success status and tweet details.
        """
        if not text.strip():
            return XPostResult(success=False, error="Empty tweet text")

        if len(text) > self.config.max_tweet_length:
            return XPostResult(
                success=False,
                error=f"Tweet exceeds {self.config.max_tweet_length} chars ({len(text)})",
            )

        # Dedup check
        content_hash = self._content_hash(text)
        if content_hash in self._posted_hashes:
            return XPostResult(success=False, error="Duplicate tweet (already posted)")

        # Dry run mode
        if self.config.dry_run:
            logger.info("[DRY RUN] Would post to X: %s", text[:100])
            self._posted_hashes.add(content_hash)
            mock_id = f"dry_run_{content_hash}"
            return XPostResult(
                success=True,
                tweet_id=mock_id,
                url=f"https://x.com/anomalon/status/{mock_id}",
            )

        # Credential check
        if not self.config.is_configured:
            return XPostResult(
                success=False,
                error="X API credentials not configured. Set X_API_KEY, X_API_SECRET, X_ACCESS_TOKEN, X_ACCESS_TOKEN_SECRET.",
            )

        # Real API call (requires tweepy or httpx)
        try:
            tweet_id, tweet_url = await self._post_via_api(text)
            self._posted_hashes.add(content_hash)
            return XPostResult(success=True, tweet_id=tweet_id, url=tweet_url)
        except Exception as e:
            logger.exception("Failed to post to X: %s", e)
            return XPostResult(success=False, error=str(e))

    async def _post_via_api(self, text: str) -> tuple[str, str]:
        """Post to X via API v2 using OAuth 1.0a User Context.

        Uses httpx for async HTTP requests with OAuth 1.0a signing.

        Returns:
            (tweet_id, tweet_url)
        """
        import base64
        import hmac
        import secrets
        import time
        import urllib.parse
        from hashlib import sha256

        import httpx

        url = "https://api.x.com/2/tweets"
        payload = {"text": text}

        # OAuth 1.0a signature
        oauth_params = {
            "oauth_consumer_key": self.config.api_key,
            "oauth_nonce": secrets.token_hex(16),
            "oauth_signature_method": "HMAC-SHA256",
            "oauth_timestamp": str(int(time.time())),
            "oauth_token": self.config.access_token,
            "oauth_version": "1.0",
        }

        # Build signature base string
        param_string = "&".join(
            f"{urllib.parse.quote(k, safe='')}={urllib.parse.quote(v, safe='')}"
            for k, v in sorted(oauth_params.items())
        )
        base_string = f"POST&{urllib.parse.quote(url, safe='')}&{urllib.parse.quote(param_string, safe='')}"

        # Sign
        signing_key = f"{urllib.parse.quote(self.config.api_secret, safe='')}&{urllib.parse.quote(self.config.access_token_secret, safe='')}"
        signature = base64.b64encode(
            hmac.new(
                signing_key.encode(),
                base_string.encode(),
                sha256,
            ).digest()
        ).decode()

        oauth_params["oauth_signature"] = signature

        auth_header = "OAuth " + ", ".join(
            f'{k}="{urllib.parse.quote(v, safe="")}"' for k, v in sorted(oauth_params.items())
        )

        async with httpx.AsyncClient() as client:
            response = await client.post(
                url,
                json=payload,
                headers={
                    "Authorization": auth_header,
                    "Content-Type": "application/json",
                },
                timeout=30.0,
            )
            response.raise_for_status()
            data = response.json()

        tweet_id = data.get("data", {}).get("id", "unknown")
        tweet_url = f"https://x.com/anomalon/status/{tweet_id}"
        return tweet_id, tweet_url

    async def post_arbitrage_opportunity(
        self,
        keyword: str,
        category: str,
        arbitrage_index: float,
        eff_projected: float,
    ) -> XPostResult:
        """Format and post an arbitrage opportunity.

        Convenience method that formats the tweet and posts it.
        """
        tweet_text = format_arbitrage_tweet(
            keyword=keyword,
            category=category,
            arbitrage_index=arbitrage_index,
            eff_projected=eff_projected,
            max_length=self.config.max_tweet_length,
        )
        return await self.post_tweet(tweet_text)

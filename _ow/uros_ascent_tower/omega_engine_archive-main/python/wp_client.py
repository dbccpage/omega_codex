"""
--- yaml
title: wp_client
file_name: wp_client.py
file_location: ~/anomalon/anomalon_kernel/application/services/publisher/wp_client.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""WordPress REST API client for creating drafts from high-confidence claims.

Uses Application Password auth (WP_APP_PASSWORD). Creates drafts via
POST /wp-json/wp/v2/posts with status=draft. Optional Arbitrage Section
includes Linguistic Proof (most relevant Russian sentence from langwire DB).
Media upload via POST /wp-json/wp/v2/media (raw binary body + headers).
"""

import html
import os
from pathlib import Path
from typing import Any

import httpx
import structlog

from anomalon_kernel.application.services.publisher.langwire_sentences import get_relevant_russian_sentence

logger = structlog.get_logger()

ARBITRAGE_SECTION_HEADING = "Arbitrage Section"
LINGUISTIC_PROOF_HEADING = "Linguistic Proof"


def _get_wp_config() -> tuple[str, str, str]:
    """Return (site_url, username, app_password) from env."""
    site = (os.getenv("WP_SITE_URL") or "").strip().rstrip("/")
    user = (os.getenv("WP_USERNAME") or "").strip()
    password = (os.getenv("WP_APP_PASSWORD") or "").strip()
    return site, user, password


def _escape_html(s: str) -> str:
    """Escape HTML entities for safe inclusion in post content."""
    return html.escape(s, quote=True)


def is_configured() -> bool:
    """True if WP_SITE_URL, WP_USERNAME, and WP_APP_PASSWORD are set."""
    site, user, password = _get_wp_config()
    return bool(site and user and password)


async def create_draft(
    title: str,
    content: str,
    metadata: dict[str, Any] | None = None,
    *,
    include_arbitrage_section: bool = False,
    claim_text: str | None = None,
) -> dict[str, Any]:
    """Create a WordPress post as draft.

    Args:
        title: Post title.
        content: Post body (HTML or plain text; stored as-is).
        metadata: Optional extra fields (e.g. categories, tags, featured_media).
        include_arbitrage_section: If True, append Arbitrage Section with Linguistic Proof.
        claim_text: Query context for Linguistic Proof (claim or post summary); used when include_arbitrage_section is True.

    Returns:
        Dict with keys: success (bool), post_id (int | None), url (str | None), error (str | None).
        On success, response may include id, link from WordPress.
    """
    if include_arbitrage_section:
        query = (claim_text or title or content or "")[:2000]
        russian_sentence = await get_relevant_russian_sentence(query)
        if russian_sentence:
            content = (
                content.rstrip()
                + "\n\n<h2>"
                + ARBITRAGE_SECTION_HEADING
                + "</h2>\n<h3>"
                + LINGUISTIC_PROOF_HEADING
                + "</h3>\n<p>"
                + _escape_html(russian_sentence)
                + "</p>\n"
            )
        else:
            content = (
                content.rstrip()
                + "\n\n<h2>"
                + ARBITRAGE_SECTION_HEADING
                + "</h2>\n<h3>"
                + LINGUISTIC_PROOF_HEADING
                + "</h3>\n<p>(No Russian sentence found for this claim.)</p>\n"
            )

    site, username, app_password = _get_wp_config()
    if not site or not username or not app_password:
        logger.warning("WordPress not configured; set WP_SITE_URL, WP_USERNAME, WP_APP_PASSWORD")
        return {
            "success": False,
            "post_id": None,
            "url": None,
            "error": "WordPress not configured. Set WP_SITE_URL, WP_USERNAME, WP_APP_PASSWORD.",
        }

    url = f"{site}/wp-json/wp/v2/posts"
    post_data: dict[str, Any] = {
        "title": title,
        "content": content,
        "status": "draft",
    }
    if metadata:
        for key in ("categories", "tags", "featured_media"):
            if key in metadata and metadata[key] is not None:
                post_data[key] = metadata[key]

    try:
        async with httpx.AsyncClient(timeout=30.0) as client:
            response = await client.post(
                url,
                json=post_data,
                auth=(username, app_password),
            )
        if response.status_code in (200, 201):
            data = response.json()
            post_id = data.get("id")
            link = data.get("link")
            logger.info("WordPress draft created", post_id=post_id, url=link)
            return {
                "success": True,
                "post_id": post_id,
                "url": link,
                "error": None,
            }
        # Truncate response body to avoid logging sensitive/large payloads
        error_body = response.text[:500] if response.text else ""
        if len(response.text) > 500:
            error_body += "... (truncated)"
        error_msg = f"API error: {response.status_code} - {error_body}"
        logger.error("WordPress create_draft failed", error=error_msg)
        return {
            "success": False,
            "post_id": None,
            "url": None,
            "error": error_msg,
        }
    except httpx.TimeoutException:
        logger.error("WordPress API timeout")
        return {
            "success": False,
            "post_id": None,
            "url": None,
            "error": "WordPress API timeout",
        }
    except httpx.RequestError as e:
        logger.error("WordPress request error", error=str(e))
        return {
            "success": False,
            "post_id": None,
            "url": None,
            "error": str(e),
        }
    except Exception as e:
        logger.exception("WordPress create_draft unexpected error")
        return {
            "success": False,
            "post_id": None,
            "url": None,
            "error": str(e),
        }


async def upload_media(file_path: Path | str) -> dict[str, Any]:
    """Upload a file to WordPress media library.

    Sends raw binary body with Content-Disposition and Content-Type.
    Required env: WP_SITE_URL, WP_USERNAME, WP_APP_PASSWORD.

    Args:
        file_path: Path to the image/file to upload.

    Returns:
        Dict with success (bool), url (str | None), media_id (int | None), error (str | None).
    """
    path = Path(file_path)
    if not path.is_file():
        return {
            "success": False,
            "url": None,
            "media_id": None,
            "error": f"File not found: {path}",
        }
    site, username, app_password = _get_wp_config()
    if not site or not username or not app_password:
        return {
            "success": False,
            "url": None,
            "media_id": None,
            "error": "WordPress not configured. Set WP_SITE_URL, WP_USERNAME, WP_APP_PASSWORD.",
        }

    url = f"{site}/wp-json/wp/v2/media"
    suffix = path.suffix.lower()
    content_type = (
        "image/png" if suffix == ".png" else "image/jpeg" if suffix in (".jpg", ".jpeg") else "application/octet-stream"
    )
    disposition = f'attachment; filename="{path.name}"'

    try:
        body = path.read_bytes()
        async with httpx.AsyncClient(timeout=60.0) as client:
            response = await client.post(
                url,
                content=body,
                headers={
                    "Content-Type": content_type,
                    "Content-Disposition": disposition,
                },
                auth=(username, app_password),
            )
        if response.status_code in (200, 201):
            data = response.json()
            source_url = data.get("source_url") or data.get("guid", {}).get("raw")
            media_id = data.get("id")
            logger.info("WordPress media uploaded", media_id=media_id, url=source_url)
            return {
                "success": True,
                "url": source_url,
                "media_id": media_id,
                "error": None,
            }
        return {
            "success": False,
            "url": None,
            "media_id": None,
            "error": f"API error: {response.status_code} - {response.text}",
        }
    except Exception as e:
        logger.exception("WordPress upload_media error")
        return {
            "success": False,
            "url": None,
            "media_id": None,
            "error": str(e),
        }

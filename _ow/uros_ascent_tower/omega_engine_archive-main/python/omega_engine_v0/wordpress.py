"""
--- yaml
title: wordpress
file_name: wordpress.py
file_location: ~/anomalon/anomalon_kernel/agents/content/publishers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
WordPress REST API publisher.

STORY-027-04: WordPress Mirror Sync

Syncs content to WordPress via REST API using Application Passwords.
"""

import os
from dataclasses import dataclass

import httpx
import structlog

logger = structlog.get_logger()


@dataclass(frozen=True)
class WordPressPublishResult:
    """Result of WordPress publish operation."""

    success: bool
    post_id: int | None
    url: str | None
    error: str | None


class WordPressPublisher:
    """Publisher for WordPress sites via REST API.

    Uses Application Passwords authentication (WordPress 5.6+).
    """

    def __init__(
        self,
        site_url: str | None = None,
        username: str | None = None,
        app_password: str | None = None,
    ):
        """Initialize WordPress publisher.

        Args:
            site_url: WordPress site URL (defaults to WP_SITE_URL env var)
            username: WordPress username (defaults to WP_USERNAME env var)
            app_password: Application password (defaults to WP_APP_PASSWORD env var)
        """
        site = site_url or os.getenv("WP_SITE_URL") or ""
        self.site_url: str = site.rstrip("/") if site else ""
        self.username: str = username or os.getenv("WP_USERNAME") or ""
        self.app_password: str = app_password or os.getenv("WP_APP_PASSWORD") or ""

    def is_configured(self) -> bool:
        """Check if publisher is properly configured.

        Returns:
            True if all required settings are present
        """
        return bool(self.site_url and self.username and self.app_password)

    def get_api_url(self, endpoint: str) -> str:
        """Get full API URL for endpoint.

        Args:
            endpoint: REST API endpoint (e.g., 'posts', 'media')

        Returns:
            Full API URL
        """
        return f"{self.site_url}/wp-json/wp/v2/{endpoint}"

    def convert_markdown_to_html(self, content: str) -> str:
        """Convert markdown to WordPress-compatible HTML.

        Note: For full conversion, consider using a markdown library.
        This is a basic implementation.

        Args:
            content: Markdown content

        Returns:
            HTML content
        """
        # Basic conversions - in production, use a proper markdown parser
        import re

        html = content

        # Headers
        html = re.sub(r"^### (.+)$", r"<h3>\1</h3>", html, flags=re.MULTILINE)
        html = re.sub(r"^## (.+)$", r"<h2>\1</h2>", html, flags=re.MULTILINE)
        html = re.sub(r"^# (.+)$", r"<h1>\1</h1>", html, flags=re.MULTILINE)

        # Bold and italic
        html = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", html)
        html = re.sub(r"\*(.+?)\*", r"<em>\1</em>", html)

        # Links
        html = re.sub(r"\[([^\]]+)\]\(([^)]+)\)", r'<a href="\2">\1</a>', html)

        # Code blocks
        html = re.sub(r"```(\w*)\n([\s\S]*?)```", r"<pre><code>\2</code></pre>", html)
        html = re.sub(r"`([^`]+)`", r"<code>\1</code>", html)

        # LaTeX: Convert to WordPress shortcode
        html = re.sub(r"\$\$([^$]+)\$\$", r"[latex display=true]\1[/latex]", html)
        html = re.sub(r"\$([^$]+)\$", r"[latex]\1[/latex]", html)

        # Paragraphs (simple approach)
        paragraphs = html.split("\n\n")
        html = "\n\n".join(f"<p>{p}</p>" if not p.startswith("<") else p for p in paragraphs)

        return html

    async def publish(
        self,
        title: str,
        content: str,
        categories: list[int] | None = None,
        tags: list[int] | None = None,
        status: str = "publish",
        featured_media: int | None = None,
    ) -> WordPressPublishResult:
        """Publish content to WordPress.

        Args:
            title: Post title
            content: Post content (markdown or HTML)
            categories: List of category IDs
            tags: List of tag IDs
            status: Post status (publish, draft, pending)
            featured_media: Media ID for featured image

        Returns:
            WordPressPublishResult with success status and URL
        """
        if not self.is_configured():
            logger.warning("WordPress publisher not configured")
            return WordPressPublishResult(
                success=False,
                post_id=None,
                url=None,
                error="WordPress not configured. Set WP_SITE_URL, WP_USERNAME, WP_APP_PASSWORD env vars.",
            )

        try:
            # Convert markdown to HTML
            html_content = self.convert_markdown_to_html(content)

            # Prepare post data
            post_data: dict[str, str | list[int] | int] = {
                "title": title,
                "content": html_content,
                "status": status,
            }

            if categories:
                post_data["categories"] = categories
            if tags:
                post_data["tags"] = tags
            if featured_media:
                post_data["featured_media"] = featured_media

            # Make API request
            async with httpx.AsyncClient(timeout=30.0) as client:
                response = await client.post(
                    self.get_api_url("posts"),
                    json=post_data,
                    auth=(self.username, self.app_password),
                )

                if response.status_code in (200, 201):
                    data = response.json()
                    post_id = data.get("id")
                    url = data.get("link")

                    logger.info(
                        "WordPress post published",
                        post_id=post_id,
                        url=url,
                    )

                    return WordPressPublishResult(
                        success=True,
                        post_id=post_id,
                        url=url,
                        error=None,
                    )
                else:
                    error_msg = f"API error: {response.status_code} - {response.text}"
                    logger.error("WordPress publish failed", error=error_msg)
                    return WordPressPublishResult(
                        success=False,
                        post_id=None,
                        url=None,
                        error=error_msg,
                    )

        except httpx.TimeoutException:
            logger.error("WordPress API timeout")
            return WordPressPublishResult(
                success=False,
                post_id=None,
                url=None,
                error="WordPress API timeout",
            )
        except httpx.RequestError as e:
            logger.error("WordPress request error", error=str(e))
            return WordPressPublishResult(
                success=False,
                post_id=None,
                url=None,
                error=f"Request error: {e}",
            )
        except Exception as e:
            logger.error("WordPress publish failed", error=str(e))
            return WordPressPublishResult(
                success=False,
                post_id=None,
                url=None,
                error=str(e),
            )

    async def update(
        self,
        post_id: int,
        title: str | None = None,
        content: str | None = None,
    ) -> WordPressPublishResult:
        """Update existing WordPress post.

        Args:
            post_id: WordPress post ID
            title: New title (optional)
            content: New content (optional)

        Returns:
            WordPressPublishResult with success status
        """
        if not self.is_configured():
            return WordPressPublishResult(
                success=False,
                post_id=None,
                url=None,
                error="WordPress not configured",
            )

        try:
            post_data = {}
            if title:
                post_data["title"] = title
            if content:
                post_data["content"] = self.convert_markdown_to_html(content)

            async with httpx.AsyncClient(timeout=30.0) as client:
                response = await client.post(
                    f"{self.get_api_url('posts')}/{post_id}",
                    json=post_data,
                    auth=(self.username, self.app_password),
                )

                if response.status_code == 200:
                    data = response.json()
                    return WordPressPublishResult(
                        success=True,
                        post_id=data.get("id"),
                        url=data.get("link"),
                        error=None,
                    )
                else:
                    return WordPressPublishResult(
                        success=False,
                        post_id=None,
                        url=None,
                        error=f"API error: {response.status_code}",
                    )

        except Exception as e:
            return WordPressPublishResult(
                success=False,
                post_id=None,
                url=None,
                error=str(e),
            )

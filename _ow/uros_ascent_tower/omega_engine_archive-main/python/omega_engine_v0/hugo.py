"""
--- yaml
title: hugo
file_name: hugo.py
file_location: ~/anomalon/anomalon_kernel/agents/content/publishers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Hugo static site publisher.

STORY-027-03: Hugo Publisher Integration

Generates Hugo-compatible markdown with frontmatter and deploys to content directory.
Supports KaTeX for LaTeX rendering.
"""

import os
import re
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path

import structlog

logger = structlog.get_logger()


@dataclass(frozen=True)
class HugoPublishResult:
    """Result of Hugo publish operation."""

    success: bool
    file_path: str | None
    url: str | None
    error: str | None


class HugoPublisher:
    """Publisher for Hugo static sites.

    Generates Hugo-compatible markdown with frontmatter and optional
    KaTeX math block support.
    """

    def __init__(self, content_dir: str | None = None, base_url: str = "https://ooutwire.com"):
        """Initialize Hugo publisher.

        Args:
            content_dir: Path to Hugo content directory. If None, uses HUGO_CONTENT_DIR env var.
            base_url: Base URL for published content.
        """
        self.content_dir = content_dir or os.getenv("HUGO_CONTENT_DIR")
        self.service_base_url = base_url.rstrip("/")

    def generate_frontmatter(
        self,
        title: str,
        date: datetime | None = None,
        author: str = "ooutwire",
        categories: list[str] | None = None,
        tags: list[str] | None = None,
        description: str | None = None,
        draft: bool = False,
        math: bool = True,
    ) -> str:
        """Generate Hugo frontmatter.

        Args:
            title: Post title
            date: Publication date (defaults to now)
            author: Author name
            categories: List of categories
            tags: List of tags
            description: Meta description
            draft: Whether post is a draft
            math: Enable KaTeX math rendering

        Returns:
            YAML frontmatter string
        """
        date = date or datetime.now()
        categories = categories or ["General"]
        tags = tags or []

        lines = [
            "---",
            f'title: "{title}"',
            f"date: {date.strftime('%Y-%m-%dT%H:%M:%S%z')}",
            f"author: {author}",
        ]

        # Categories
        lines.append("categories:")
        for cat in categories:
            lines.append(f"  - {cat}")

        # Tags
        if tags:
            lines.append("tags:")
            for tag in tags:
                lines.append(f"  - {tag}")

        lines.append(f'description: "{description or title}"')
        lines.append(f"draft: {str(draft).lower()}")
        lines.append(f"math: {str(math).lower()}")
        lines.append("---")

        return "\n".join(lines)

    def convert_latex_to_katex(self, content: str) -> str:
        """Convert LaTeX blocks to Hugo KaTeX shortcode format.

        Args:
            content: Content with $...$ and $$...$$ LaTeX blocks

        Returns:
            Content with KaTeX-compatible blocks
        """
        # Display math: $$...$$ stays as-is (Hugo's goldmark handles this)
        # Inline math: $...$ stays as-is

        # However, for complex expressions, we can wrap them in shortcodes
        # For now, keep the standard LaTeX notation which Hugo/KaTeX supports

        return content

    def slugify(self, title: str) -> str:
        """Convert title to URL-friendly slug.

        Args:
            title: Original title

        Returns:
            URL-friendly slug
        """
        # Convert to lowercase
        slug = title.lower()
        # Replace spaces and special chars with hyphens
        slug = re.sub(r"[^a-z0-9]+", "-", slug)
        # Remove leading/trailing hyphens
        slug = slug.strip("-")
        # Limit length
        return slug[:80]

    def generate_post(
        self,
        title: str,
        content: str,
        categories: list[str] | None = None,
        tags: list[str] | None = None,
        description: str | None = None,
        author: str = "ooutwire",
        date: datetime | None = None,
    ) -> str:
        """Generate complete Hugo post markdown.

        Args:
            title: Post title
            content: Post content (markdown)
            categories: List of categories
            tags: List of tags
            description: Meta description
            author: Author name
            date: Publication date

        Returns:
            Complete Hugo post markdown
        """
        frontmatter = self.generate_frontmatter(
            title=title,
            date=date,
            author=author,
            categories=categories,
            tags=tags,
            description=description,
        )

        # Convert LaTeX if needed
        content = self.convert_latex_to_katex(content)

        # Combine frontmatter and content
        return f"{frontmatter}\n\n{content}"

    def publish(
        self,
        title: str,
        content: str,
        categories: list[str] | None = None,
        tags: list[str] | None = None,
        description: str | None = None,
        author: str = "ooutwire",
        date: datetime | None = None,
        section: str = "posts",
    ) -> HugoPublishResult:
        """Publish content to Hugo site.

        Args:
            title: Post title
            content: Post content (markdown)
            categories: List of categories
            tags: List of tags
            description: Meta description
            author: Author name
            date: Publication date
            section: Hugo content section (e.g., 'posts', 'blog')

        Returns:
            HugoPublishResult with success status and URL
        """
        if not self.content_dir:
            logger.warning("Hugo content directory not configured")
            return HugoPublishResult(
                success=False,
                file_path=None,
                url=None,
                error="Hugo content directory not configured. Set HUGO_CONTENT_DIR env var.",
            )

        try:
            # Generate the post
            post_content = self.generate_post(
                title=title,
                content=content,
                categories=categories,
                tags=tags,
                description=description,
                author=author,
                date=date,
            )

            # Create file path
            slug = self.slugify(title)
            date_prefix = (date or datetime.now()).strftime("%Y-%m-%d")
            filename = f"{date_prefix}-{slug}.md"

            section_dir = Path(self.content_dir) / section
            section_dir.mkdir(parents=True, exist_ok=True)

            file_path = section_dir / filename

            # Write the file
            file_path.write_text(post_content, encoding="utf-8")

            # Construct URL
            url = f"{self.service_base_url}/{section}/{slug}/"

            logger.info(
                "Hugo post published",
                file_path=str(file_path),
                url=url,
            )

            return HugoPublishResult(
                success=True,
                file_path=str(file_path),
                url=url,
                error=None,
            )

        except OSError as e:
            logger.error("Failed to write Hugo post", error=str(e))
            return HugoPublishResult(
                success=False,
                file_path=None,
                url=None,
                error=f"Failed to write file: {e}",
            )
        except Exception as e:
            logger.error("Hugo publish failed", error=str(e))
            return HugoPublishResult(
                success=False,
                file_path=None,
                url=None,
                error=str(e),
            )

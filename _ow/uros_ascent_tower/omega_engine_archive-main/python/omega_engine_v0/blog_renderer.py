"""
--- yaml
title: blog_renderer
file_name: blog_renderer.py
file_location: ~/anomalon/anomalon_kernel/application/services/blog_renderer.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Blog Post Renderer -- transforms Lesson JSON into WordPress HTML.

STORY-122-004: Sprint 122.

Converts Education Pipeline JSON output into WordPress-ready HTML with:
- Markdown-to-HTML conversion (headers, bold, italic, links, code blocks)
- LaTeX expression formatting for WordPress compatibility
- Image tag injection at anchor points
- SEO metadata extraction (meta_description, focus_keyword)
"""

from __future__ import annotations

import html
import logging
import re
from dataclasses import dataclass
from typing import Any

logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class RenderedPost:
    """WordPress-ready rendered blog post."""

    html: str
    meta_description: str
    focus_keyword: str
    image_refs: list[str]


class BlogPostRenderer:
    """Transforms Lesson JSON artifacts into WordPress-ready HTML.

    Responsibilities:
    1. Convert Markdown headers to <h2>/<h3> hierarchy
    2. Inject <img> tags for visual proof images at correct anchor points
    3. Format LaTeX blocks for WordPress compatibility
    4. Generate meta_description from summary content
    5. Generate focus_keyword from lesson topic
    6. Produce RenderedPost ready for WordPressPublisher
    """

    def _convert_markdown_to_html(self, text: str) -> str:
        """Convert markdown to WordPress-compatible HTML."""
        result = text

        # Code blocks (must be done before inline code)
        result = re.sub(
            r"```(\w*)\n([\s\S]*?)```",
            lambda m: f'<pre><code class="{m.group(1)}">{html.escape(m.group(2))}</code></pre>',
            result,
        )

        # Inline code
        result = re.sub(r"`([^`]+)`", r"<code>\1</code>", result)

        # Headers (h4 before h3 before h2, skip h1 -- that's the post title)
        result = re.sub(r"^#### (.+)$", r"<h4>\1</h4>", result, flags=re.MULTILINE)
        result = re.sub(r"^### (.+)$", r"<h3>\1</h3>", result, flags=re.MULTILINE)
        result = re.sub(r"^## (.+)$", r"<h2>\1</h2>", result, flags=re.MULTILINE)
        result = re.sub(r"^# (.+)$", r"<h2>\1</h2>", result, flags=re.MULTILINE)

        # Bold and italic (bold first to handle ***)
        result = re.sub(r"\*\*\*(.+?)\*\*\*", r"<strong><em>\1</em></strong>", result)
        result = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", result)
        result = re.sub(r"\*(.+?)\*", r"<em>\1</em>", result)

        # Links
        result = re.sub(r"\[([^\]]+)\]\(([^)]+)\)", r'<a href="\2">\1</a>', result)

        # Display LaTeX (before inline to avoid conflicts)
        result = re.sub(
            r"\$\$([^$]+)\$\$",
            r'<div class="math-display">\[latex display="true"\]\1\[/latex\]</div>',
            result,
        )

        # Inline LaTeX
        result = re.sub(
            r"(?<!\$)\$(?!\$)([^$]+?)\$(?!\$)",
            r"[latex]\1[/latex]",
            result,
        )

        # Paragraphs: wrap non-tag lines in <p> tags
        lines = result.split("\n\n")
        wrapped: list[str] = []
        for line in lines:
            stripped = line.strip()
            if not stripped:
                continue
            # Don't wrap lines that already start with HTML tags
            if re.match(r"^<(h[1-6]|pre|div|ul|ol|li|table|blockquote|img|figure)", stripped):
                wrapped.append(stripped)
            elif stripped.startswith("<!--"):
                wrapped.append(stripped)
            else:
                wrapped.append(f"<p>{stripped}</p>")

        result = "\n\n".join(wrapped)
        return result

    def _inject_images(self, html_content: str, image_paths: list[str]) -> tuple[str, list[str]]:
        """Inject <img> tags at <!-- VISUAL_PROOF:N --> anchors or after first h2.

        Returns:
            Tuple of (modified HTML, list of image refs used)
        """
        used_refs: list[str] = []

        # First, try anchor-based injection: <!-- VISUAL_PROOF:N -->
        for i, path in enumerate(image_paths):
            anchor = f"<!-- VISUAL_PROOF:{i} -->"
            if anchor in html_content:
                img_tag = (
                    f'<figure class="visual-proof">'
                    f'<img src="{path}" alt="Visual proof {i + 1}" '
                    f'class="visual-proof-img" loading="lazy" />'
                    f"</figure>"
                )
                html_content = html_content.replace(anchor, img_tag)
                used_refs.append(path)

        # For any remaining images not placed by anchors, inject after first <h2>
        remaining = [p for p in image_paths if p not in used_refs]
        if remaining:
            h2_match = re.search(r"(</h2>)", html_content)
            if h2_match:
                insert_pos = h2_match.end()
                img_tags = "\n".join(
                    f'<figure class="visual-proof">'
                    f'<img src="{path}" alt="Visual proof" '
                    f'class="visual-proof-img" loading="lazy" />'
                    f"</figure>"
                    for path in remaining
                )
                html_content = html_content[:insert_pos] + "\n" + img_tags + html_content[insert_pos:]
                used_refs.extend(remaining)

        return html_content, used_refs

    def _extract_meta_description(self, lesson_json: dict[str, Any]) -> str:
        """Generate meta_description from lesson summary/hook content.

        Truncates to <= 160 chars.
        """
        # Try to find summary in various locations
        summary = ""

        # Check for summary in sections
        sections = lesson_json.get("sections", [])
        for section in sections:
            if "summary" in section.get("title", "").lower():
                summary = section.get("content", "")
                break

        # Fallback: use first section content or description
        if not summary:
            summary = lesson_json.get("description", "")
        if not summary and sections:
            summary = sections[0].get("content", "")

        # Fallback: use lesson topic
        if not summary:
            topic = lesson_json.get("topic", "")
            summary = f"Learn about {topic}" if topic else "Educational content"

        # Clean markdown formatting
        summary = re.sub(r"[#*`\[\]()]", "", summary)
        summary = re.sub(r"\s+", " ", summary).strip()

        # Truncate to 160 chars at word boundary
        if len(summary) > 160:
            summary = summary[:157]
            last_space = summary.rfind(" ")
            if last_space > 100:
                summary = summary[:last_space]
            summary += "..."

        return summary

    def _extract_focus_keyword(self, lesson_json: dict[str, Any]) -> str:
        """Generate focus_keyword from lesson topic."""
        topic = lesson_json.get("topic", "")
        if not topic:
            topic = lesson_json.get("lesson_code", "")
        if not topic:
            topic = lesson_json.get("title", "")

        # Clean and lowercase
        keyword = re.sub(r"[^\w\s-]", "", topic).strip().lower()
        return keyword

    def _build_content_from_json(self, lesson_json: dict[str, Any]) -> str:
        """Build markdown content from lesson JSON structure."""
        parts: list[str] = []

        # Title/topic as intro context
        lesson_json.get("topic", "")

        # Process sections
        sections = lesson_json.get("sections", [])
        if not sections:
            # Try alternate structures
            sections = lesson_json.get("compressed_sections", [])
        if not sections:
            sections = lesson_json.get("expanded_sections", [])

        for i, section in enumerate(sections):
            title = section.get("title", f"Section {i + 1}")
            content = section.get("content", "")

            if title:
                parts.append(f"## {title}")
            if content:
                parts.append(content)

            # Add visual proof anchor
            parts.append(f"<!-- VISUAL_PROOF:{i} -->")

        return "\n\n".join(parts)

    def render(
        self,
        lesson_json: dict[str, Any],
        image_paths: list[str] | None = None,
    ) -> RenderedPost:
        """Render Lesson JSON into WordPress-ready HTML.

        Args:
            lesson_json: JSON output from Education Pipeline
            image_paths: List of image file paths from VisualProofEngine

        Returns:
            RenderedPost with HTML, SEO metadata, and image references
        """
        image_paths = image_paths or []

        # 1. Build markdown content from JSON
        markdown_content = self._build_content_from_json(lesson_json)

        # 2. Convert markdown to HTML
        html_content = self._convert_markdown_to_html(markdown_content)

        # 3. Inject images
        html_content, used_refs = self._inject_images(html_content, image_paths)

        # 4. Handle missing image paths gracefully -- remove unused anchors
        html_content = re.sub(r"<!-- VISUAL_PROOF:\d+ -->", "", html_content)

        # 5. Extract SEO metadata
        meta_description = self._extract_meta_description(lesson_json)
        focus_keyword = self._extract_focus_keyword(lesson_json)

        return RenderedPost(
            html=html_content.strip(),
            meta_description=meta_description,
            focus_keyword=focus_keyword,
            image_refs=used_refs,
        )

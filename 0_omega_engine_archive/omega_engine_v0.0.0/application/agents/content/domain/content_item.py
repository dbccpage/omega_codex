"""
--- yaml
title: content_item
file_name: content_item.py
file_location: ~/anomalon/anomalon_kernel/agents/content/domain/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Content Item aggregate root.

Core entity for content pipeline tracking.
"""

from dataclasses import dataclass, field
from datetime import datetime
from uuid import UUID

from .value_objects import ContentStatus, OutputFormat, SourceType


@dataclass(frozen=True)
class ContentOutput:
    """Content output in a specific format.

    Immutable child entity of ContentItem.

    Attributes:
        output_id: Unique output identifier
        format: Output format (blog_post, video_script, etc.)
        content: Rendered content
        created_at: Creation timestamp
    """

    output_id: UUID
    format: OutputFormat
    content: str
    created_at: datetime

    def to_dict(self) -> dict:
        """Convert to dictionary for JSON serialization."""
        return {
            "output_id": str(self.output_id),
            "format": self.format.value,
            "content": self.content[:500] + "..." if len(self.content) > 500 else self.content,
            "created_at": self.created_at.isoformat(),
        }


@dataclass(frozen=True)
class ContentItem:
    """Content item aggregate root.

    Tracks a piece of content through the pipeline from
    source ingestion to publication.

    Attributes:
        content_id: Unique content identifier
        source_path: Path to source content
        source_type: Type of source (triangles, sadc, etc.)
        title: Content title
        status: Current pipeline status
        metadata: Additional metadata
        outputs: List of generated outputs
        created_at: Creation timestamp
        updated_at: Last update timestamp
    """

    content_id: UUID
    source_path: str
    source_type: SourceType
    title: str
    status: ContentStatus = ContentStatus.CREATED
    metadata: dict = field(default_factory=dict)
    outputs: tuple[ContentOutput, ...] = field(default_factory=tuple)
    created_at: datetime = field(default_factory=datetime.now)
    updated_at: datetime = field(default_factory=datetime.now)

    def with_status(self, new_status: ContentStatus) -> "ContentItem":
        """Return new ContentItem with updated status.

        Args:
            new_status: New pipeline status

        Returns:
            New ContentItem instance with updated status
        """
        return ContentItem(
            content_id=self.content_id,
            source_path=self.source_path,
            source_type=self.source_type,
            title=self.title,
            status=new_status,
            metadata=self.metadata,
            outputs=self.outputs,
            created_at=self.created_at,
            updated_at=datetime.now(),
        )

    def with_output(self, output: ContentOutput) -> "ContentItem":
        """Return new ContentItem with added output.

        Args:
            output: New content output to add

        Returns:
            New ContentItem instance with added output
        """
        return ContentItem(
            content_id=self.content_id,
            source_path=self.source_path,
            source_type=self.source_type,
            title=self.title,
            status=self.status,
            metadata=self.metadata,
            outputs=(*self.outputs, output),
            created_at=self.created_at,
            updated_at=datetime.now(),
        )

    def to_dict(self) -> dict:
        """Convert to dictionary for JSON serialization."""
        return {
            "content_id": str(self.content_id),
            "source_path": self.source_path,
            "source_type": self.source_type.value,
            "title": self.title,
            "status": self.status.value,
            "metadata": self.metadata,
            "outputs": [o.to_dict() for o in self.outputs],
            "created_at": self.created_at.isoformat(),
            "updated_at": self.updated_at.isoformat(),
        }

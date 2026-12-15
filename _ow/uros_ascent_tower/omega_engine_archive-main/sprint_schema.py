# sprint_schema.py
from __future__ import annotations

from datetime import date
from typing import List, Literal, Optional

from pydantic import BaseModel, Field, model_validator


class Estimate(BaseModel):
    """Story points, hours, or any numeric estimate."""
    value: float = Field(..., description="Numeric estimate")
    unit: Literal["sp", "h"] = Field("sp", description="sp = story points, h = hours")

class Person(BaseModel):
    name: str
    email: Optional[str] = None

class Tag(BaseModel):
    name: str
    color: Optional[str] = None   # e.g. "#ff9900"

class Story(BaseModel):
    id: str = Field(..., description="Unique identifier, e.g. US-1234")
    title: str
    description: Optional[str] = None
    owner: Person
    estimate: Estimate
    tags: List[Tag] = []
    blockers: List[str] = []               # IDs of other stories
    acceptance_criteria: List[str] = []    # bullet points
    # optional extra fields
    epic: Optional[str] = None
    priority: Optional[int] = None

class Sprint(BaseModel):
    sprint_number: int
    start_date: date
    end_date: date
    goal: Optional[str] = None
    stories: List[Story]

    @model_validator(mode='after')
    def end_after_start(self):
        if self.end_date <= self.start_date:
            raise ValueError("end_date must be after start_date")
        return self

    @model_validator(mode='after')
    def unique_story_ids(self):
        ids = [s.id for s in self.stories]
        if len(set(ids)) != len(ids):
            raise ValueError("Story IDs must be unique within a sprint")
        return self

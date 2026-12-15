"""
--- yaml
title: messages
file_name: messages.py
file_location: ~/anomalon/anomalon_kernel/domain/messages.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from datetime import datetime
from typing import Optional, List, Dict, Any
import json
from decimal import Decimal

from sqlalchemy import (
    Boolean,
    Column,
    DateTime,
    Float,
    ForeignKey,
    Integer,
    String,
    Text,
    func,
    Numeric
)
from sqlalchemy.orm import DeclarativeBase, Mapped, mapped_column, relationship

class Base(DeclarativeBase):
    pass

class ScrapedProfile(Base):
    __tablename__ = "scraped_profiles"

    profile_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    session_id: Mapped[Optional[int]] = mapped_column(Integer)
    platform: Mapped[str] = mapped_column(String)
    username: Mapped[str] = mapped_column(String)
    display_name: Mapped[Optional[str]] = mapped_column(String)
    claimed_age: Mapped[Optional[int]] = mapped_column(Integer)
    claimed_gender: Mapped[Optional[str]] = mapped_column(String)
    claimed_location: Mapped[Optional[str]] = mapped_column(String)
    headline: Mapped[Optional[str]] = mapped_column(Text)
    bio_text: Mapped[Optional[str]] = mapped_column(Text)
    profile_created_onsite_date: Mapped[Optional[datetime]] = mapped_column(DateTime)
    last_login_onsite_date: Mapped[Optional[datetime]] = mapped_column(DateTime)
    photo_count: Mapped[int] = mapped_column(Integer, default=0)
    external_handles_json: Mapped[Optional[str]] = mapped_column(Text)
    profile_url: Mapped[Optional[str]] = mapped_column(String)
    initial_p_scam: Mapped[Optional[Decimal]] = mapped_column(Numeric)
    signal_count: Mapped[int] = mapped_column(Integer, default=0)
    status: Mapped[Optional[str]] = mapped_column(String)
    status_changed_date: Mapped[Optional[datetime]] = mapped_column(DateTime)
    status_notes: Mapped[Optional[str]] = mapped_column(Text)
    scraped_date: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)

    # Relationships
    messages: Mapped[List["Message"]] = relationship("Message", back_populates="profile")
    images: Mapped[List["ProfileImage"]] = relationship("ProfileImage", back_populates="profile")


class Message(Base):
    __tablename__ = "messages"

    message_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    profile_id: Mapped[int] = mapped_column(Integer, ForeignKey("scraped_profiles.profile_id"))
    session_id: Mapped[Optional[int]] = mapped_column(Integer)
    direction: Mapped[str] = mapped_column(String)  # 'sent' or 'received'
    message_number: Mapped[int] = mapped_column(Integer)
    template_id: Mapped[Optional[int]] = mapped_column(Integer, ForeignKey("message_templates.template_id"))
    message_text: Mapped[str] = mapped_column(Text)
    sent_at: Mapped[Optional[datetime]] = mapped_column(DateTime)
    got_response: Mapped[Optional[bool]] = mapped_column(Boolean)
    response_received_at: Mapped[Optional[datetime]] = mapped_column(DateTime)
    response_time_minutes: Mapped[Optional[int]] = mapped_column(Integer)
    response_contains_redirect: Mapped[Optional[bool]] = mapped_column(Boolean)
    redirect_platform: Mapped[Optional[str]] = mapped_column(String)
    redirect_handle: Mapped[Optional[str]] = mapped_column(String)
    response_sentiment: Mapped[Optional[str]] = mapped_column(String)
    conversation_ended: Mapped[bool] = mapped_column(Boolean, default=False)
    end_reason: Mapped[Optional[str]] = mapped_column(String)

    profile: Mapped["ScrapedProfile"] = relationship("ScrapedProfile", back_populates="messages")


class MessageTemplate(Base):
    __tablename__ = "message_templates"

    template_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    template_name: Mapped[str] = mapped_column(String)
    template_category: Mapped[str] = mapped_column(String)
    template_text: Mapped[str] = mapped_column(Text)
    variables: Mapped[Optional[str]] = mapped_column(Text)
    times_used: Mapped[int] = mapped_column(Integer, default=0)
    response_count: Mapped[int] = mapped_column(Integer, default=0)
    platform_redirect_rate: Mapped[Optional[float]] = mapped_column(Float)
    is_active: Mapped[bool] = mapped_column(Boolean, default=True)


class ProfileImage(Base):
    __tablename__ = "profile_images"

    image_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    profile_id: Mapped[int] = mapped_column(Integer, ForeignKey("scraped_profiles.profile_id"))
    source_url: Mapped[str] = mapped_column(String)
    image_type: Mapped[str] = mapped_column(String)
    position: Mapped[int] = mapped_column(Integer)
    mime_type: Mapped[str] = mapped_column(String)
    file_size: Mapped[int] = mapped_column(Integer)
    width: Mapped[Optional[int]] = mapped_column(Integer)
    height: Mapped[Optional[int]] = mapped_column(Integer)
    has_exif: Mapped[bool] = mapped_column(Boolean, default=False)
    camera_make: Mapped[Optional[str]] = mapped_column(String)
    camera_model: Mapped[Optional[str]] = mapped_column(String)
    date_taken: Mapped[Optional[datetime]] = mapped_column(DateTime)
    is_modified: Mapped[Optional[bool]] = mapped_column(Boolean)
    perceptual_hash: Mapped[Optional[str]] = mapped_column(String)
    downloaded_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)

    profile: Mapped["ScrapedProfile"] = relationship("ScrapedProfile", back_populates="images")

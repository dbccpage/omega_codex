"""
Message API endpoints for generating intro messages and tracking conversations.
"""

import asyncio
import base64
import hashlib
import ipaddress
import json
import random
import socket
from datetime import datetime
from decimal import Decimal
from io import BytesIO
from typing import Dict, List, Optional
from urllib.parse import urlparse, urlunparse

import httpx
from fastapi import APIRouter, Depends, HTTPException
from fastapi.responses import Response
from PIL import Image
from PIL.ExifTags import TAGS
from pydantic import BaseModel, Field
from sqlalchemy import delete, func, select
from sqlalchemy.orm import Session

from anomalon_kernel.infrastructure.database import get_sdlc_session
from backend.logging_config import get_logger, set_context
from backend.models import Message, MessageTemplate, ProfileImage, ScrapedProfile

log = get_logger(__name__)

router = APIRouter(prefix="/api/messages", tags=["messages"])


# === Request/Response Models ===


class ProfileCreate(BaseModel):
    """Request to save a scraped profile."""

    platform: str = "AFF"
    username: str
    display_name: Optional[str] = None
    claimed_age: Optional[int] = None
    claimed_gender: Optional[str] = None
    claimed_location: Optional[str] = None
    headline: Optional[str] = None
    bio_text: Optional[str] = None
    profile_created_onsite_date: Optional[str] = None
    last_login_onsite_date: Optional[str] = None
    photo_count: int = 0
    external_handles: Optional[List[dict]] = None
    profile_url: Optional[str] = None
    session_id: Optional[int] = None
    initial_p_scam: Optional[float] = None
    signal_count: int = 0


class ProfileResponse(BaseModel):
    """Response with profile data."""

    profile_id: int
    session_id: Optional[int] = None
    platform: str
    username: str
    display_name: Optional[str]
    claimed_age: Optional[int]
    claimed_gender: Optional[str]
    claimed_location: Optional[str]
    headline: Optional[str]
    profile_created_onsite_date: Optional[str]
    profile_url: Optional[str] = None
    initial_p_scam: Optional[float]
    message_count: int = 0
    status: str = "active"
    status_changed_at: Optional[datetime] = None


class ProfileStatusUpdate(BaseModel):
    """Request to update profile status."""

    status: str = Field(..., description="Profile status: active, deactivated, blocked, archived")
    notes: Optional[str] = None


class TemplateCreate(BaseModel):
    """Request to create a message template."""

    template_name: str
    template_category: str = "intro"
    template_text: str
    variables: Optional[List[str]] = None


class TemplateResponse(BaseModel):
    """Response with template data."""

    template_id: int
    template_name: str
    template_category: str
    template_text: str
    times_used: int
    response_count: int
    response_rate: Optional[float] = None
    platform_redirect_rate: Optional[float] = None


class GenerateIntroRequest(BaseModel):
    """Request to generate an intro message."""

    profile_id: int
    template_id: Optional[int] = None  # If None, randomly select


class GenerateIntroResponse(BaseModel):
    """Response with generated intro message."""

    message_text: str
    template_id: int
    template_name: str
    profile_username: str
    variables_used: dict


class RecordMessageRequest(BaseModel):
    """Request to record a sent message."""

    profile_id: int
    template_id: Optional[int] = None
    message_text: str
    session_id: Optional[int] = None


class RecordResponseRequest(BaseModel):
    """Request to record a response received."""

    message_id: int
    got_response: bool
    response_contains_redirect: bool = False
    redirect_platform: Optional[str] = None
    redirect_handle: Optional[str] = None
    response_sentiment: Optional[str] = None
    conversation_ended: bool = False
    end_reason: Optional[str] = None


class MessageResponse(BaseModel):
    """Response with message data."""

    message_id: int
    profile_id: int
    direction: str
    message_number: int
    message_text: str
    sent_at: datetime
    got_response: Optional[bool]
    response_time_minutes: Optional[int]
    response_contains_redirect: Optional[bool]


class ConversationStats(BaseModel):
    """Statistics about messaging experiments."""

    total_intros_sent: int
    total_responses: int
    response_rate: float
    avg_response_time_hours: Optional[float]
    redirect_rate: float
    avg_messages_before_redirect: Optional[float]


class ImageUpload(BaseModel):
    """Request to upload/save an image for a profile."""

    source_url: str
    image_data_base64: str  # Base64 encoded image data
    mime_type: str = "image/jpeg"
    image_type: str = "photo"  # photo, video_thumb, verification
    position: int = 0
    original_filename: Optional[str] = None


class FetchImageRequest(BaseModel):
    """Request to fetch and save an image from URL."""

    url: str
    profile_id: int
    position: int = 0
    image_type: str = "photo"


class ImageResponse(BaseModel):
    """Response with image metadata (no binary data)."""

    image_id: int
    profile_id: int
    source_url: str
    image_type: str
    position: int
    mime_type: str
    file_size: int
    width: Optional[int]
    height: Optional[int]
    has_exif: bool
    camera_make: Optional[str]
    camera_model: Optional[str]
    date_taken: Optional[datetime]
    is_modified: Optional[bool]
    perceptual_hash: Optional[str]
    downloaded_at: datetime


class ImageAnalysisResult(BaseModel):
    """Results from image analysis."""

    has_exif: bool = False
    camera_make: Optional[str] = None
    camera_model: Optional[str] = None
    date_taken: Optional[datetime] = None
    gps_latitude: Optional[float] = None
    gps_longitude: Optional[float] = None
    width: Optional[int] = None
    height: Optional[int] = None
    exif_data: Optional[dict] = None


# === Intro Message Templates ===

DEFAULT_TEMPLATES = [
    {
        "name": "Simple Hello",
        "category": "intro",
        "text": "Hey {name}, how's it going? I noticed we're both in the {location} area. What brings you to AFF?",
        "variables": ["name", "location"],
    },
    {
        "name": "Compliment Opener",
        "category": "intro",
        "text": "Hi {name}! I really liked your profile. You seem like someone who knows what they want. I'm curious - what are you hoping to find here?",
        "variables": ["name"],
    },
    {
        "name": "Direct Approach",
        "category": "intro",
        "text": "Hey {name}, I'll be straightforward - I'm looking for real connections, not time-wasters. Your profile caught my eye. Are you actually active on here?",
        "variables": ["name"],
    },
    {
        "name": "Question Starter",
        "category": "intro",
        "text": "Hi {name}! Quick question - how long have you been on AFF? I'm trying to figure out if anyone real is actually on here lol",
        "variables": ["name"],
    },
    {
        "name": "Local Focus",
        "category": "intro",
        "text": "Hey! I see you're in {location}. I'm in the area too. Do you ever actually meet up with people from here or is it all just chatting?",
        "variables": ["location"],
    },
    {
        "name": "Casual Interest",
        "category": "intro",
        "text": "Hi {name}, your headline caught my attention. What's the story behind it?",
        "variables": ["name"],
    },
]


# === Endpoints ===


def _parse_optional_datetime(value: Optional[str]) -> Optional[datetime]:
    if not value:
        return None

    cleaned = value.strip().replace("Z", "+00:00")
    if not cleaned:
        return None

    try:
        return datetime.fromisoformat(cleaned)
    except ValueError:
        try:
            return datetime.strptime(cleaned, "%Y-%m-%d")
        except ValueError:
            log.debug(f"Failed to parse datetime '{value}'")
            return None


@router.post("/profiles", response_model=ProfileResponse)
async def save_profile(
    request: ProfileCreate,
    db: Session = Depends(get_scams_session),
):
    """Save a scraped profile to the database."""
    # Check if profile already exists
    existing = db.execute(
        select(ScrapedProfile).where(
            ScrapedProfile.platform == request.platform,
            ScrapedProfile.username == request.username,
        )
    ).scalar_one_or_none()

    if existing:
        profile_created_dt = _parse_optional_datetime(request.profile_created_onsite_date)
        last_login_dt = _parse_optional_datetime(request.last_login_onsite_date)

        # Update existing profile
        existing.claimed_age = request.claimed_age
        existing.claimed_gender = request.claimed_gender
        existing.claimed_location = request.claimed_location
        existing.headline = request.headline
        existing.bio_text = request.bio_text
        existing.profile_created_onsite_date = profile_created_dt
        existing.last_login_onsite_date = last_login_dt
        existing.photo_count = request.photo_count
        existing.external_handles_json = json.dumps(request.external_handles) if request.external_handles else None
        existing.initial_p_scam = Decimal(str(request.initial_p_scam)) if request.initial_p_scam else None
        existing.signal_count = request.signal_count
        if request.session_id:
            existing.session_id = request.session_id
        db.commit()
        profile = existing
    else:
        profile_created_dt = _parse_optional_datetime(request.profile_created_onsite_date)
        last_login_dt = _parse_optional_datetime(request.last_login_onsite_date)

        # Create new profile
        profile = ScrapedProfile(
            platform=request.platform,
            username=request.username,
            display_name=request.display_name,
            claimed_age=request.claimed_age,
            claimed_gender=request.claimed_gender,
            claimed_location=request.claimed_location,
            headline=request.headline,
            bio_text=request.bio_text,
            profile_created_onsite_date=profile_created_dt,
            last_login_onsite_date=last_login_dt,
            photo_count=request.photo_count,
            external_handles_json=json.dumps(request.external_handles) if request.external_handles else None,
            profile_url=request.profile_url,
            session_id=request.session_id,
            initial_p_scam=Decimal(str(request.initial_p_scam)) if request.initial_p_scam else None,
            signal_count=request.signal_count,
        )
        db.add(profile)
        db.commit()
        db.refresh(profile)

    return ProfileResponse(
        profile_id=profile.profile_id,
        platform=profile.platform,
        username=profile.username,
        display_name=profile.display_name,
        claimed_age=profile.claimed_age,
        claimed_gender=profile.claimed_gender,
        claimed_location=profile.claimed_location,
        headline=profile.headline,
        profile_created_onsite_date=str(profile.profile_created_onsite_date)
        if profile.profile_created_onsite_date
        else None,
        initial_p_scam=float(profile.initial_p_scam) if profile.initial_p_scam else None,
        message_count=len(profile.messages) if profile.messages else 0,
        status=profile.status or "active",
        status_changed_at=profile.status_changed_date,
    )


@router.get("/profiles", response_model=List[ProfileResponse])
async def list_profiles(
    skip: int = 0,
    limit: int = 50,
    session_id: Optional[int] = None,
    has_messages: Optional[bool] = None,
    db: Session = Depends(get_scams_session),
):
    """List scraped profiles, optionally filtered by session."""
    query = select(ScrapedProfile).order_by(ScrapedProfile.scraped_date.desc())

    if session_id is not None:
        query = query.where(ScrapedProfile.session_id == session_id)

    if has_messages is True:
        query = query.where(ScrapedProfile.messages.any())
    elif has_messages is False:
        query = query.where(~ScrapedProfile.messages.any())

    query = query.offset(skip).limit(limit)
    profiles = db.execute(query).scalars().all()

    return [
        ProfileResponse(
            profile_id=p.profile_id,
            session_id=p.session_id,
            platform=p.platform,
            username=p.username,
            display_name=p.display_name,
            claimed_age=p.claimed_age,
            claimed_gender=p.claimed_gender,
            claimed_location=p.claimed_location,
            headline=p.headline,
            profile_created_onsite_date=str(p.profile_created_onsite_date) if p.profile_created_onsite_date else None,
            profile_url=p.profile_url,
            initial_p_scam=float(p.initial_p_scam) if p.initial_p_scam else None,
            message_count=len(p.messages) if p.messages else 0,
            status=p.status or "active",
            status_changed_at=p.status_changed_date,
        )
        for p in profiles
    ]


@router.get("/profiles/{profile_id}", response_model=ProfileResponse)
async def get_profile(
    profile_id: int,
    db: Session = Depends(get_scams_session),
):
    """Get a single profile by ID."""
    profile = db.get(ScrapedProfile, profile_id)
    if not profile:
        raise HTTPException(status_code=404, detail="Profile not found")

    return ProfileResponse(
        profile_id=profile.profile_id,
        session_id=profile.session_id,
        platform=profile.platform,
        username=profile.username,
        display_name=profile.display_name,
        claimed_age=profile.claimed_age,
        claimed_gender=profile.claimed_gender,
        claimed_location=profile.claimed_location,
        headline=profile.headline,
        profile_created_onsite_date=str(profile.profile_created_onsite_date)
        if profile.profile_created_onsite_date
        else None,
        profile_url=profile.profile_url,
        initial_p_scam=float(profile.initial_p_scam) if profile.initial_p_scam else None,
        message_count=len(profile.messages) if profile.messages else 0,
        status=profile.status or "active",
        status_changed_at=profile.status_changed_date,
    )


@router.patch("/profiles/{profile_id}/status", response_model=ProfileResponse)
async def update_profile_status(
    profile_id: int,
    request: ProfileStatusUpdate,
    db: Session = Depends(get_scams_session),
):
    """Update a profile's status (e.g., mark as deactivated)."""
    profile = db.get(ScrapedProfile, profile_id)
    if not profile:
        raise HTTPException(status_code=404, detail="Profile not found")

    profile.status = request.status
    profile.status_changed_date = datetime.utcnow()
    if request.notes:
        profile.status_notes = request.notes

    db.commit()
    db.refresh(profile)

    return ProfileResponse(
        profile_id=profile.profile_id,
        session_id=profile.session_id,
        platform=profile.platform,
        username=profile.username,
        display_name=profile.display_name,
        claimed_age=profile.claimed_age,
        claimed_gender=profile.claimed_gender,
        claimed_location=profile.claimed_location,
        headline=profile.headline,
        profile_created_onsite_date=str(profile.profile_created_onsite_date)
        if profile.profile_created_onsite_date
        else None,
        profile_url=profile.profile_url,
        initial_p_scam=float(profile.initial_p_scam) if profile.initial_p_scam else None,
        message_count=len(profile.messages) if profile.messages else 0,
        status=profile.status,
        status_changed_at=profile.status_changed_date,
    )


@router.delete("/profiles/{profile_id}")
async def delete_profile(
    profile_id: int,
    db: Session = Depends(get_scams_session),
):
    """Delete a profile and all associated data (images, messages)."""
    profile = db.get(ScrapedProfile, profile_id)
    if not profile:
        raise HTTPException(status_code=404, detail="Profile not found")

    username = profile.username

    # Delete associated images
    db.execute(delete(ProfileImage).where(ProfileImage.profile_id == profile_id))

    # Delete associated messages
    db.execute(delete(Message).where(Message.profile_id == profile_id))

    # Delete the profile
    db.delete(profile)
    db.commit()

    return {"status": "deleted", "profile_id": profile_id, "username": username}


@router.post("/templates", response_model=TemplateResponse)
async def create_template(
    request: TemplateCreate,
    db: Session = Depends(get_scams_session),
):
    """Create a new message template."""
    template = MessageTemplate(
        template_name=request.template_name,
        template_category=request.template_category,
        template_text=request.template_text,
        variables=json.dumps(request.variables) if request.variables else None,
    )
    db.add(template)
    db.commit()
    db.refresh(template)

    return TemplateResponse(
        template_id=template.template_id,
        template_name=template.template_name,
        template_category=template.template_category,
        template_text=template.template_text,
        times_used=template.times_used,
        response_count=template.response_count,
    )


@router.get("/templates", response_model=List[TemplateResponse])
async def list_templates(
    category: Optional[str] = None,
    db: Session = Depends(get_scams_session),
):
    """List message templates."""
    query = select(MessageTemplate).where(MessageTemplate.is_active.is_(True))
    if category:
        query = query.where(MessageTemplate.template_category == category)

    templates = db.execute(query).scalars().all()

    return [
        TemplateResponse(
            template_id=t.template_id,
            template_name=t.template_name,
            template_category=t.template_category,
            template_text=t.template_text,
            times_used=t.times_used,
            response_count=t.response_count,
            response_rate=t.response_count / t.times_used if t.times_used > 0 else None,
            platform_redirect_rate=float(t.platform_redirect_rate) if t.platform_redirect_rate else None,
        )
        for t in templates
    ]


@router.post("/templates/seed")
async def seed_default_templates(
    db: Session = Depends(get_scams_session),
):
    """Seed the database with default intro templates."""
    added = 0
    for tmpl in DEFAULT_TEMPLATES:
        existing = db.execute(
            select(MessageTemplate).where(MessageTemplate.template_name == tmpl["name"])
        ).scalar_one_or_none()

        if not existing:
            template = MessageTemplate(
                template_name=tmpl["name"],
                template_category=tmpl["category"],
                template_text=tmpl["text"],
                variables=json.dumps(tmpl["variables"]),
            )
            db.add(template)
            added += 1

    db.commit()
    return {"message": f"Seeded {added} templates", "total": len(DEFAULT_TEMPLATES)}


@router.post("/generate-intro", response_model=GenerateIntroResponse)
async def generate_intro_message(
    request: GenerateIntroRequest,
    db: Session = Depends(get_scams_session),
):
    """Generate an intro message for a profile."""
    # Get profile
    profile = db.get(ScrapedProfile, request.profile_id)
    if not profile:
        raise HTTPException(status_code=404, detail="Profile not found")

    # Get template
    if request.template_id:
        template = db.get(MessageTemplate, request.template_id)
        if not template:
            raise HTTPException(status_code=404, detail="Template not found")
    else:
        # Randomly select an intro template
        templates = (
            db.execute(
                select(MessageTemplate).where(
                    MessageTemplate.template_category == "intro",
                    MessageTemplate.is_active.is_(True),
                )
            )
            .scalars()
            .all()
        )

        if not templates:
            raise HTTPException(
                status_code=404, detail="No intro templates available. Run POST /api/messages/templates/seed first."
            )

        template = random.choice(templates)

    # Build variables
    variables = {}
    template_vars = json.loads(template.variables) if template.variables else []

    for var in template_vars:
        if var == "name":
            # Use display name or username
            variables["name"] = profile.display_name or profile.username.split("_")[0].title()
        elif var == "location":
            # Extract city from location
            if profile.claimed_location:
                location_parts = profile.claimed_location.split(",")
                variables["location"] = location_parts[0].strip()
            else:
                variables["location"] = "the area"

    # Fill in template
    message_text = template.template_text
    for var, value in variables.items():
        message_text = message_text.replace(f"{{{var}}}", value)

    return GenerateIntroResponse(
        message_text=message_text,
        template_id=template.template_id,
        template_name=template.template_name,
        profile_username=profile.username,
        variables_used=variables,
    )


@router.post("/record-sent", response_model=MessageResponse)
async def record_message_sent(
    request: RecordMessageRequest,
    db: Session = Depends(get_scams_session),
):
    """Record that a message was sent to a profile."""
    # Get profile
    profile = db.get(ScrapedProfile, request.profile_id)
    if not profile:
        raise HTTPException(status_code=404, detail="Profile not found")

    # Count existing messages to this profile
    message_count = (
        db.execute(
            select(func.count(Message.message_id)).where(
                Message.profile_id == request.profile_id,
                Message.direction == "sent",
            )
        ).scalar()
        or 0
    )

    # Create message record
    message = Message(
        profile_id=request.profile_id,
        session_id=request.session_id,
        direction="sent",
        message_number=message_count + 1,
        template_id=request.template_id,
        message_text=request.message_text,
        sent_at=datetime.utcnow(),
    )
    db.add(message)

    # Update template usage count
    if request.template_id:
        template = db.get(MessageTemplate, request.template_id)
        if template:
            template.times_used += 1

    db.commit()
    db.refresh(message)

    return MessageResponse(
        message_id=message.message_id,
        profile_id=message.profile_id,
        direction=message.direction,
        message_number=message.message_number,
        message_text=message.message_text,
        sent_at=message.sent_at,
        got_response=message.got_response,
        response_time_minutes=message.response_time_minutes,
        response_contains_redirect=message.response_contains_redirect,
    )


@router.post("/record-response", response_model=MessageResponse)
async def record_response(
    request: RecordResponseRequest,
    db: Session = Depends(get_scams_session),
):
    """Record that a response was received (or not)."""
    message = db.get(Message, request.message_id)
    if not message:
        raise HTTPException(status_code=404, detail="Message not found")

    # Update message
    message.got_response = request.got_response
    message.response_received_at = datetime.utcnow() if request.got_response else None
    message.response_contains_redirect = request.response_contains_redirect
    message.redirect_platform = request.redirect_platform
    message.redirect_handle = request.redirect_handle
    message.response_sentiment = request.response_sentiment
    message.conversation_ended = request.conversation_ended
    message.end_reason = request.end_reason

    if request.got_response and message.sent_at:
        delta = datetime.utcnow() - message.sent_at
        message.response_time_minutes = int(delta.total_seconds() / 60)

    # Update template stats
    if message.template_id:
        template = db.get(MessageTemplate, message.template_id)
        if template and request.got_response:
            template.response_count += 1

    db.commit()
    db.refresh(message)

    return MessageResponse(
        message_id=message.message_id,
        profile_id=message.profile_id,
        direction=message.direction,
        message_number=message.message_number,
        message_text=message.message_text,
        sent_at=message.sent_at,
        got_response=message.got_response,
        response_time_minutes=message.response_time_minutes,
        response_contains_redirect=message.response_contains_redirect,
    )


@router.get("/stats", response_model=ConversationStats)
async def get_stats(
    db: Session = Depends(get_scams_session),
):
    """Get overall messaging experiment statistics."""
    # Total intros sent (message_number = 1)
    total_intros = (
        db.execute(
            select(func.count(Message.message_id)).where(
                Message.direction == "sent",
                Message.message_number == 1,
            )
        ).scalar()
        or 0
    )

    # Total responses
    total_responses = (
        db.execute(
            select(func.count(Message.message_id)).where(
                Message.direction == "sent",
                Message.got_response.is_(True),
            )
        ).scalar()
        or 0
    )

    # Redirects
    total_redirects = (
        db.execute(
            select(func.count(Message.message_id)).where(
                Message.response_contains_redirect.is_(True),
            )
        ).scalar()
        or 0
    )

    # Average response time
    avg_response_time = db.execute(
        select(func.avg(Message.response_time_minutes)).where(
            Message.got_response.is_(True),
            Message.response_time_minutes.isnot(None),
        )
    ).scalar()

    return ConversationStats(
        total_intros_sent=total_intros,
        total_responses=total_responses,
        response_rate=total_responses / total_intros if total_intros > 0 else 0,
        avg_response_time_hours=avg_response_time / 60 if avg_response_time else None,
        redirect_rate=total_redirects / total_responses if total_responses > 0 else 0,
        avg_messages_before_redirect=None,  # TODO: Calculate
    )


@router.get("/profile/{profile_id}/conversation", response_model=List[MessageResponse])
async def get_conversation(
    profile_id: int,
    db: Session = Depends(get_scams_session),
):
    """Get all messages for a profile."""
    messages = (
        db.execute(select(Message).where(Message.profile_id == profile_id).order_by(Message.sent_at)).scalars().all()
    )

    return [
        MessageResponse(
            message_id=m.message_id,
            profile_id=m.profile_id,
            direction=m.direction,
            message_number=m.message_number,
            message_text=m.message_text,
            sent_at=m.sent_at,
            got_response=m.got_response,
            response_time_minutes=m.response_time_minutes,
            response_contains_redirect=m.response_contains_redirect,
        )
        for m in messages
    ]


# === Image Management ===


def _coerce_exif_value(value: object) -> str:
    if isinstance(value, bytes):
        return value.decode("utf-8", errors="ignore")
    return str(value)


def _parse_exif_to_strings(exif, tags_map: dict) -> Dict[str, str]:
    parsed: Dict[str, str] = {}
    for tag_id, value in exif.items():
        tag = tags_map.get(tag_id, str(tag_id))
        parsed[str(tag)] = _coerce_exif_value(value)
    return parsed


def _extract_camera_info(exif_data: Dict[str, str]) -> tuple[Optional[str], Optional[str], Optional[datetime]]:
    date_taken: Optional[datetime] = None
    date_str = exif_data.get("DateTimeOriginal")
    if date_str:
        try:
            date_taken = datetime.strptime(date_str, "%Y:%m:%d %H:%M:%S")
        except (ValueError, TypeError) as ex:
            log.debug(f"Failed to parse EXIF date '{date_str}': {ex}")

    return exif_data.get("Make"), exif_data.get("Model"), date_taken


def _extract_image_metadata_pil(image_data: bytes) -> ImageAnalysisResult:
    try:
        with Image.open(BytesIO(image_data)) as img:
            exif = img.getexif()
            if not exif:
                return ImageAnalysisResult(width=img.width, height=img.height)

            parsed_exif = _parse_exif_to_strings(exif, TAGS)
            camera_make, camera_model, date_taken = _extract_camera_info(parsed_exif)

            return ImageAnalysisResult(
                width=img.width,
                height=img.height,
                has_exif=True,
                camera_make=camera_make,
                camera_model=camera_model,
                date_taken=date_taken,
                exif_data=parsed_exif,
            )
    except Exception:
        log.error("Error extracting image metadata via PIL", exc_info=True)
        return ImageAnalysisResult()


def extract_image_metadata(image_data: bytes) -> ImageAnalysisResult:
    """Extract EXIF and other metadata from image bytes using forensics module (fallback to PIL)."""
    try:
        from backend.analysis.image_forensics import analyze_image
    except ImportError:
        return _extract_image_metadata_pil(image_data)

    try:
        forensics = analyze_image(image_data)
        return ImageAnalysisResult(
            width=forensics.width,
            height=forensics.height,
            has_exif=forensics.has_exif,
            camera_make=forensics.camera_make,
            camera_model=forensics.camera_model,
            date_taken=forensics.date_taken,
            gps_latitude=forensics.gps_latitude,
            gps_longitude=forensics.gps_longitude,
            exif_data=forensics.exif_data,
        )
    except Exception:
        log.debug("Forensics analysis failed; falling back to PIL extraction", exc_info=True)
        return _extract_image_metadata_pil(image_data)


def compute_image_hash(image_data: bytes) -> tuple:
    """Compute MD5 and perceptual hash for an image."""
    # MD5 used for fingerprinting/deduplication only, not security
    md5 = hashlib.md5(image_data, usedforsecurity=False).hexdigest()
    phash = None

    try:
        with Image.open(BytesIO(image_data)) as img:
            gray = img.convert("L").resize((8, 8))
            pixels = list(gray.getdata())
            avg = sum(pixels) / len(pixels)

            bits = "".join("1" if p > avg else "0" for p in pixels)
            phash = f"{int(bits, 2):016x}"
    except Exception as e:
        # Unexpected error computing phash; log for debugging
        log.warning(f"Could not compute perceptual hash: {e}")

    return md5, phash


@router.post("/profiles/{profile_id}/images", response_model=ImageResponse)
async def upload_profile_image(
    profile_id: int,
    request: ImageUpload,
    db: Session = Depends(get_scams_session),
):
    """Upload and save an image for a profile."""
    set_context(profile_id=profile_id)
    log.info("Uploading image", profile_id=profile_id, source_url=request.source_url[:50])

    # Verify profile exists
    profile = db.get(ScrapedProfile, profile_id)
    if not profile:
        log.warning("Profile not found for image upload", profile_id=profile_id)
        raise HTTPException(status_code=404, detail="Profile not found")

    # Decode base64 image data
    try:
        image_data = base64.b64decode(request.image_data_base64)
        log.debug("Decoded image data", size_bytes=len(image_data))
    except Exception as e:
        log.error("Invalid base64 image data", error=str(e))
        raise HTTPException(status_code=400, detail=f"Invalid base64 image data: {e}") from e

    # Check if we already have this image (by source URL)
    existing = db.execute(
        select(ProfileImage).where(ProfileImage.profile_id == profile_id, ProfileImage.source_url == request.source_url)
    ).scalar_one_or_none()

    if existing:
        return ImageResponse(
            image_id=existing.image_id,
            profile_id=existing.profile_id,
            source_url=existing.source_url,
            image_type=existing.image_type,
            position=existing.position,
            mime_type=existing.mime_type,
            file_size=existing.file_size,
            width=existing.width,
            height=existing.height,
            has_exif=existing.has_exif,
            camera_make=existing.camera_make,
            camera_model=existing.camera_model,
            date_taken=existing.date_taken,
            is_modified=existing.is_modified,
            perceptual_hash=existing.perceptual_hash,
            downloaded_at=existing.downloaded_at,
        )

    # Extract metadata
    metadata = extract_image_metadata(image_data)

    # Compute hashes
    md5_hash, perceptual_hash = compute_image_hash(image_data)

    # Create image record
    image = ProfileImage(
        profile_id=profile_id,
        source_url=request.source_url,
        image_type=request.image_type,
        position=request.position,
        image_data=image_data,
        mime_type=request.mime_type,
        file_size=len(image_data),
        original_filename=request.original_filename,
        width=metadata.width,
        height=metadata.height,
        has_exif=metadata.has_exif,
        exif_data=json.dumps(metadata.exif_data) if metadata.exif_data else None,
        camera_make=metadata.camera_make,
        camera_model=metadata.camera_model,
        date_taken=metadata.date_taken,
        gps_latitude=metadata.gps_latitude,
        gps_longitude=metadata.gps_longitude,
        md5_hash=md5_hash,
        perceptual_hash=perceptual_hash,
    )

    db.add(image)
    db.commit()
    db.refresh(image)

    return ImageResponse(
        image_id=image.image_id,
        profile_id=image.profile_id,
        source_url=image.source_url,
        image_type=image.image_type,
        position=image.position,
        mime_type=image.mime_type,
        file_size=image.file_size,
        width=image.width,
        height=image.height,
        has_exif=image.has_exif,
        camera_make=image.camera_make,
        camera_model=image.camera_model,
        date_taken=image.date_taken,
        is_modified=image.is_modified,
        perceptual_hash=image.perceptual_hash,
        downloaded_at=image.downloaded_at,
    )


@router.get("/profiles/{profile_id}/images", response_model=List[ImageResponse])
async def list_profile_images(
    profile_id: int,
    db: Session = Depends(get_scams_session),
):
    """List all images for a profile."""
    images = (
        db.execute(select(ProfileImage).where(ProfileImage.profile_id == profile_id).order_by(ProfileImage.position))
        .scalars()
        .all()
    )

    return [
        ImageResponse(
            image_id=img.image_id,
            profile_id=img.profile_id,
            source_url=img.source_url,
            image_type=img.image_type,
            position=img.position,
            mime_type=img.mime_type,
            file_size=img.file_size,
            width=img.width,
            height=img.height,
            has_exif=img.has_exif,
            camera_make=img.camera_make,
            camera_model=img.camera_model,
            date_taken=img.date_taken,
            is_modified=img.is_modified,
            perceptual_hash=img.perceptual_hash,
            downloaded_at=img.downloaded_at,
        )
        for img in images
    ]


@router.get("/images/{image_id}")
async def get_image(
    image_id: int,
    db: Session = Depends(get_scams_session),
):
    """Get the actual image binary data."""
    image = db.get(ProfileImage, image_id)
    if not image:
        raise HTTPException(status_code=404, detail="Image not found")

    return Response(
        content=image.image_data,
        media_type=image.mime_type,
        headers={"Content-Disposition": f'inline; filename="{image.original_filename or f"image_{image_id}"}"'},
    )


@router.get("/images/{image_id}/metadata", response_model=ImageResponse)
async def get_image_metadata(
    image_id: int,
    db: Session = Depends(get_scams_session),
):
    """Get image metadata without the binary data."""
    image = db.get(ProfileImage, image_id)
    if not image:
        raise HTTPException(status_code=404, detail="Image not found")

    return ImageResponse(
        image_id=image.image_id,
        profile_id=image.profile_id,
        source_url=image.source_url,
        image_type=image.image_type,
        position=image.position,
        mime_type=image.mime_type,
        file_size=image.file_size,
        width=image.width,
        height=image.height,
        has_exif=image.has_exif,
        camera_make=image.camera_make,
        camera_model=image.camera_model,
        date_taken=image.date_taken,
        is_modified=image.is_modified,
        perceptual_hash=image.perceptual_hash,
        downloaded_at=image.downloaded_at,
    )


@router.delete("/images/{image_id}")
async def delete_image(
    image_id: int,
    db: Session = Depends(get_scams_session),
):
    """Delete an image."""
    image = db.get(ProfileImage, image_id)
    if not image:
        raise HTTPException(status_code=404, detail="Image not found")

    db.delete(image)
    db.commit()

    return {"message": "Image deleted", "image_id": image_id}


@router.get("/images/{image_id}/forensics")
async def analyze_image_forensics(
    image_id: int,
    db: Session = Depends(get_scams_session),
):
    """
    Perform comprehensive forensic analysis on an image.

    Returns detailed analysis including:
    - Manipulation detection score
    - AI generation probability
    - EXIF metadata analysis
    - Error Level Analysis (ELA)
    - Noise pattern analysis
    - Color histogram analysis
    - Red flags for scam detection
    """
    image = db.get(ProfileImage, image_id)
    if not image:
        raise HTTPException(status_code=404, detail="Image not found")

    try:
        from backend.analysis.image_forensics import analyze_for_scam_detection, analyze_image

        # Full forensic analysis
        forensics = analyze_image(image.image_data)

        # Scam detection summary
        scam_analysis = analyze_for_scam_detection(image.image_data)

        # Update the image record with analysis results
        image.is_modified = forensics.manipulation_score > 0.5
        image.modification_score = Decimal(str(forensics.manipulation_score))
        image.modification_notes = json.dumps(
            {
                "indicators": forensics.manipulation_indicators,
                "ai_indicators": forensics.ai_generation_indicators,
                "ai_probability": forensics.ai_probability,
            }
        )
        image.analyzed_at = datetime.utcnow()
        db.commit()

        return {
            "image_id": image_id,
            "profile_id": image.profile_id,
            "analysis_timestamp": datetime.utcnow().isoformat(),
            # Basic info
            "dimensions": f"{forensics.width}x{forensics.height}",
            "format": forensics.format,
            "file_size_kb": forensics.file_size // 1024,
            # Authenticity scores
            "manipulation_score": round(forensics.manipulation_score, 3),
            "ai_probability": round(forensics.ai_probability, 3),
            "is_likely_authentic": scam_analysis["is_likely_authentic"],
            # EXIF Analysis
            "exif": {
                "has_exif": forensics.has_exif,
                "metadata_stripped": forensics.metadata_stripped,
                "camera_make": forensics.camera_make,
                "camera_model": forensics.camera_model,
                "software_used": forensics.software_used,
                "date_taken": forensics.date_taken.isoformat() if forensics.date_taken else None,
                "has_gps": forensics.gps_latitude is not None,
                "gps_coordinates": {
                    "latitude": forensics.gps_latitude,
                    "longitude": forensics.gps_longitude,
                }
                if forensics.gps_latitude
                else None,
            },
            # JPEG Analysis
            "jpeg_analysis": {
                "is_jpeg": forensics.is_jpeg,
                "quality": forensics.jpeg_quality,
                "known_software_signature": forensics.known_software_signature,
                "double_compression": forensics.double_compression_detected,
            }
            if forensics.is_jpeg
            else None,
            # Error Level Analysis
            "ela": {
                "score": round(forensics.ela_score, 4),
                "suspicious_pixels": forensics.ela_suspicious_regions,
            },
            # Noise Analysis
            "noise": {
                "level": round(forensics.noise_level, 4),
                "uniformity": round(forensics.noise_uniformity, 4),
                "pattern_suspicious": forensics.noise_pattern_suspicious,
            },
            # Color Analysis
            "color": {
                "histogram_anomaly": forensics.color_histogram_anomaly,
                "distribution_score": round(forensics.color_distribution_score, 4),
            },
            # Red Flags
            "red_flags": {
                "manipulation_indicators": forensics.manipulation_indicators,
                "ai_indicators": forensics.ai_generation_indicators,
                "metadata_inconsistencies": forensics.metadata_inconsistencies,
            },
            # Hashes
            "hashes": {
                "md5": forensics.md5_hash,
                "sha256": forensics.sha256_hash,
                "perceptual": forensics.perceptual_hash,
            },
            # Summary for UI
            "summary": _generate_forensics_summary(forensics, scam_analysis),
        }

    except ImportError as e:
        raise HTTPException(
            status_code=500, detail="Forensics module not available. Install Pillow: pip install Pillow"
        ) from e
    except Exception as e:
        raise HTTPException(status_code=500, detail=f"Analysis failed: {str(e)}") from e


def _generate_forensics_summary(forensics, scam_analysis) -> dict:
    """Generate a human-readable summary of the forensic analysis."""
    verdict = "AUTHENTIC"
    confidence = "high"
    concerns = []

    if forensics.manipulation_score > 0.7:
        verdict = "LIKELY MANIPULATED"
        confidence = "high"
    elif forensics.manipulation_score > 0.5:
        verdict = "POSSIBLY MANIPULATED"
        confidence = "medium"
    elif forensics.manipulation_score > 0.3:
        verdict = "MINOR CONCERNS"
        confidence = "low"

    if forensics.ai_probability > 0.5:
        verdict = "LIKELY AI-GENERATED"
        concerns.append("High probability of AI generation")

    if forensics.metadata_stripped:
        concerns.append("EXIF metadata was stripped (common in edited photos)")

    if not forensics.camera_make and not forensics.camera_model and forensics.has_exif:
        concerns.append("Has EXIF but no camera info (possibly edited)")

    if forensics.noise_pattern_suspicious:
        concerns.append("Noise pattern suggests AI or heavy processing")

    if forensics.color_histogram_anomaly:
        concerns.append("Color histogram shows editing artifacts")

    if forensics.known_software_signature:
        if (
            "midjourney" in forensics.known_software_signature
            or "dalle" in forensics.known_software_signature
            or "stable_diffusion" in forensics.known_software_signature
        ):
            concerns.append(f"Matches {forensics.known_software_signature} signature")

    # Positive indicators
    positives = []
    if forensics.has_exif and forensics.camera_make:
        positives.append(f"Camera: {forensics.camera_make} {forensics.camera_model}")
    if forensics.gps_latitude:
        positives.append("Has GPS coordinates (likely real photo)")
    if forensics.date_taken:
        positives.append(f"Photo taken: {forensics.date_taken.strftime('%Y-%m-%d')}")

    return {
        "verdict": verdict,
        "confidence": confidence,
        "concerns": concerns,
        "positives": positives,
        "recommendation": "PROCEED WITH CAUTION" if concerns else "LIKELY AUTHENTIC PHOTO",
    }


# SSRF Protection: Whitelist of allowed image hosting domains
ALLOWED_IMAGE_HOSTS = {
    # AFF CDN domains
    "cdn.adultfriendfinder.com",
    "photos.adultfriendfinder.com",
    "images.adultfriendfinder.com",
    "pic1.aff.com",
    "pic2.aff.com",
    "pic3.aff.com",
    "pic4.aff.com",
    # Common CDN providers (add as needed)
    "i.imgur.com",
    "imgur.com",
}


def _is_allowed_image_host(hostname: Optional[str]) -> bool:
    """
    Normalize and strictly compare hostname with allowed hosts.
    - Applies lowercasing, punycode normalization, and strips trailing dot.
    - Rejects raw IP addresses (v4/v6) to prevent bypass.
    - Only exact hostname matches, no subdomains allowed.
    """
    if not hostname:
        return False

    # Remove trailing dot if present (FQDN notation)
    if hostname.endswith("."):
        hostname = hostname[:-1]

    # Lowercase and normalize
    normalized = hostname.strip().lower()

    # Try IDNA/punycode encoding for unicode-safety
    try:
        # Encode to punycode then decode back to ASCII
        normalized = normalized.encode("idna").decode("ascii")
    except UnicodeError:
        # Invalid hostname encoding - reject
        return False

    # Disallow IP addresses entirely (prevents 127.0.0.1, ::1, 169.254.169.254, etc.)
    try:
        ipaddress.ip_address(normalized)
        # If it parses as an IP, reject it
        return False
    except ValueError:
        # Not an IP address - this is expected for hostnames
        pass

    # Strict exact match only - no subdomain matching
    return normalized in ALLOWED_IMAGE_HOSTS


@router.post("/fetch-image")
async def fetch_and_save_image(
    request: FetchImageRequest,
    db: Session = Depends(get_scams_session),
):
    """
    Fetch an image from a URL and save it to the profile.
    This bypasses CORS by fetching server-side.

    SECURITY: Only whitelisted image hosts are allowed (SSRF protection).
    Uses strict hostname validation with punycode normalization and IP blocking.
    """
    # SSRF Protection: Validate URL before any network request
    parsed_url = urlparse(request.url)

    # Normalized/strict hostname extraction
    netloc = parsed_url.hostname
    if not netloc or not _is_allowed_image_host(netloc):
        raise HTTPException(status_code=400, detail="Image host not in allowed list.")
    # Rebuild safe URL: use normalized hostname, preserve port if present
    safe_netloc: str = netloc
    if parsed_url.port:
        safe_netloc = f"{netloc}:{parsed_url.port}"
    safe_url = urlunparse(
        (
            parsed_url.scheme,
            safe_netloc,
            parsed_url.path,
            parsed_url.params,
            parsed_url.query,
            parsed_url.fragment,
        )
    )

    # Validate scheme
    if parsed_url.scheme not in {"http", "https"}:
        log.warning("SSRF attempt blocked: invalid scheme", url=request.url[:100])
        raise HTTPException(status_code=400, detail="Invalid URL scheme. Only http/https allowed.")

    # Validate host against whitelist using strict normalization
    request_hostname = parsed_url.hostname
    if not request_hostname:
        raise HTTPException(status_code=400, detail="Invalid URL: no hostname")

    if not _is_allowed_image_host(request_hostname):
        log.warning("SSRF attempt blocked: host not allowed", hostname=request_hostname)
        raise HTTPException(
            status_code=400, detail="Image host not in allowed list. Contact admin to add trusted domains."
        )

    # SSRF Defense-in-Depth: Resolve hostname and block private/loopback addresses
    # This prevents DNS rebinding attacks where a whitelisted domain resolves to internal IPs
    try:
        # Use async DNS resolution to avoid blocking the event loop
        loop = asyncio.get_running_loop()
        resolved_ips = await loop.run_in_executor(None, socket.getaddrinfo, request_hostname, None)
        for family, _, _, _, sockaddr in resolved_ips:
            if family == socket.AF_INET:
                ip_str = sockaddr[0]
            elif family == socket.AF_INET6:
                ip_str = sockaddr[0]
            else:
                continue

            ip_obj = ipaddress.ip_address(ip_str)
            if (
                ip_obj.is_private
                or ip_obj.is_loopback
                or ip_obj.is_link_local
                or ip_obj.is_multicast
                or ip_obj.is_reserved
                or ip_obj.is_unspecified
            ):
                log.warning(
                    "SSRF attempt blocked: resolved IP in disallowed range", hostname=request_hostname, ip=str(ip_obj)
                )
                raise HTTPException(status_code=400, detail="Image host resolves to local or private address.")
    except socket.gaierror as e:
        log.warning("SSRF blocked: hostname resolution failed", hostname=request_hostname, error=str(e))
        raise HTTPException(status_code=400, detail="Invalid hostname: DNS resolution failed.") from e
    except HTTPException:
        # Re-raise our own HTTPExceptions
        raise
    except Exception as e:
        log.warning("SSRF blocked: unexpected error during hostname check", hostname=request_hostname, error=str(e))
        raise HTTPException(status_code=400, detail="Invalid hostname.") from e

    # Verify profile exists
    profile = db.get(ScrapedProfile, request.profile_id)
    if not profile:
        raise HTTPException(status_code=404, detail="Profile not found")

    # Check if we already have this image
    existing = db.execute(
        select(ProfileImage).where(
            ProfileImage.profile_id == request.profile_id, ProfileImage.source_url == request.url
        )
    ).scalar_one_or_none()

    if existing:
        return {"success": True, "image_id": existing.image_id, "message": "Image already exists"}

    # Fetch the image (host already validated)
    try:
        async with httpx.AsyncClient(follow_redirects=True, timeout=30.0) as client:
            response = await client.get(
                safe_url,
                headers={
                    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
                    "Accept": "image/webp,image/apng,image/*,*/*;q=0.8",
                    "Referer": "https://adultfriendfinder.com/",
                },
            )
            response.raise_for_status()
            image_data = response.content
            mime_type = response.headers.get("content-type", "image/jpeg")
    except httpx.HTTPError as e:
        log.error("Failed to fetch image", url=request.url[:100], error=str(e))
        raise HTTPException(status_code=502, detail="Failed to fetch image from remote server") from e

    # Get filename from URL
    parsed_url = urlparse(request.url)
    filename = parsed_url.path.split("/")[-1] or "image"

    # Extract metadata
    metadata = extract_image_metadata(image_data)

    # Compute hashes
    md5_hash, perceptual_hash = compute_image_hash(image_data)

    # Create image record
    new_image = ProfileImage(
        profile_id=request.profile_id,
        source_url=request.url,
        image_type=request.image_type,
        position=request.position,
        original_filename=filename,
        mime_type=mime_type.split(";")[0],  # Remove charset if present
        file_size=len(image_data),
        width=metadata.width,
        height=metadata.height,
        has_exif=metadata.has_exif,
        camera_make=metadata.camera_make,
        camera_model=metadata.camera_model,
        date_taken=metadata.date_taken,
        md5_hash=md5_hash,
        perceptual_hash=perceptual_hash,
        image_data=image_data,
        downloaded_at=datetime.utcnow(),
    )

    db.add(new_image)
    db.commit()
    db.refresh(new_image)

    return {
        "success": True,
        "image_id": new_image.image_id,
        "file_size": new_image.file_size,
        "mime_type": new_image.mime_type,
        "message": "Image saved successfully",
    }


# === Face Comparison Endpoint ===


class FaceComparisonRequest(BaseModel):
    """Request for face comparison analysis."""

    image_ids: List[int] = Field(..., min_length=2, max_length=10, description="List of image IDs to compare (2-10)")


@router.post("/images/compare-faces")
async def compare_faces_endpoint(
    request: FaceComparisonRequest,
    db: Session = Depends(get_scams_session),
):
    """
    Compare multiple images to determine if they show the same person.

    Uses Claude Vision AI to analyze facial features and provide:
    - Individual analysis of each image
    - Pairwise comparisons with confidence scores
    - Grouping by identity
    - Overall assessment and catfish likelihood

    Requires ANTHROPIC_API_KEY to be set in environment.
    """
    from backend.analysis.face_comparison import compare_faces

    # Fetch images from database
    images = []
    for img_id in request.image_ids:
        image = db.get(ProfileImage, img_id)
        if not image:
            raise HTTPException(status_code=404, detail=f"Image {img_id} not found")
        if not image.image_data:
            raise HTTPException(status_code=400, detail=f"Image {img_id} has no data")

        images.append(
            {"image_data": image.image_data, "mime_type": image.mime_type or "image/jpeg", "label": f"Image {img_id}"}
        )

    log.info(f"Comparing {len(images)} faces", image_ids=request.image_ids)

    result = await compare_faces(images)

    if not result.get("success"):
        # Log actual error for debugging, return sanitized message to user
        log.error("Face comparison failed", error=result.get("error"), image_ids=request.image_ids)
        raise HTTPException(status_code=500, detail="Face comparison failed due to an internal server error.")

    return result


@router.post("/profiles/{profile_id}/compare-all-faces")
async def compare_all_profile_faces(
    profile_id: int,
    db: Session = Depends(get_scams_session),
):
    """
    Compare all images associated with a profile.

    Fetches all images for the given profile and runs face comparison analysis.
    """
    from backend.analysis.face_comparison import compare_faces

    # Get all images for this profile
    images_query = select(ProfileImage).where(ProfileImage.profile_id == profile_id)
    result = db.execute(images_query)
    profile_images = result.scalars().all()

    if len(profile_images) < 2:
        raise HTTPException(
            status_code=400, detail=f"Profile has {len(profile_images)} images. At least 2 required for comparison."
        )

    images = []
    for img in profile_images:
        if img.image_data:
            images.append(
                {
                    "image_data": img.image_data,
                    "mime_type": img.mime_type or "image/jpeg",
                    "label": f"Image {img.image_id}",
                }
            )

    if len(images) < 2:
        raise HTTPException(status_code=400, detail="Not enough images with data for comparison")

    log.info(f"Comparing all {len(images)} faces for profile {profile_id}")

    comparison_result = await compare_faces(images)

    if not comparison_result.get("success"):
        # Log actual error for debugging, return sanitized message to user
        log.error("Face comparison failed for profile", profile_id=profile_id, error=comparison_result.get("error"))
        raise HTTPException(status_code=500, detail="Face comparison failed due to an internal server error.")

    return comparison_result

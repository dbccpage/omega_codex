"""
Profile API endpoints for scraping and analyzing dating profiles.
"""

import logging
from datetime import datetime
from typing import List, Optional

from fastapi import APIRouter, Body, Depends, HTTPException
from pydantic import BaseModel, Field
from sqlalchemy.orm import Session

from anomalon_kernel.infrastructure.database import get_auth_session
from anomalon_kernel.application.services.scrapers.aff_scraper import AFFScraper
from anomalon_kernel.application.services.scrapers.profile_analyzer import ProfileAnalyzer
from backend.serializers import build_analysis_dict, build_profile_dict, build_signals_list

log = logging.getLogger(__name__)


router = APIRouter(prefix="/api/profiles", tags=["profiles"])


# === Request/Response Models ===


class ParseProfileRequest(BaseModel):
    """Request to parse profile HTML."""

    html: str = Field(..., description="Raw HTML of the profile page")
    url: Optional[str] = Field(None, description="URL of the profile (optional)")
    platform: str = Field(default="AFF", description="Platform: AFF, Tinder, etc.")


class ExternalHandleResponse(BaseModel):
    """External platform handle."""

    platform: str
    handle: str
    source: str


class DetectedSignalResponse(BaseModel):
    """Detected signal from profile analysis."""

    signal_code: str
    weight: float
    evidence: str
    confidence: float


class ProfileResponse(BaseModel):
    """Parsed profile data."""

    username: str
    display_name: Optional[str]
    claimed_age: Optional[int]
    claimed_gender: Optional[str]
    claimed_location: Optional[str]
    marital_status: Optional[str]
    headline: Optional[str]
    bio_text: Optional[str]
    member_since: Optional[str]
    last_visit: Optional[str]
    photo_count: int
    has_verified_photos: bool
    external_handles: List[ExternalHandleResponse]
    profile_url: Optional[str]


class AnalysisResponse(BaseModel):
    """Profile analysis result."""

    p_scam: float
    p_meeting: float
    percentage: str
    recommendation: str
    signal_count: int


class ParseProfileResponse(BaseModel):
    """Full response from profile parsing and analysis."""

    profile: ProfileResponse
    detected_signals: List[DetectedSignalResponse]
    analysis: AnalysisResponse


class AnalyzeTextRequest(BaseModel):
    """Request to analyze text for external handles."""

    text: str
    source: str = Field(default="unknown", description="Where this text came from")


class AnalyzeTextResponse(BaseModel):
    """Response from text analysis."""

    external_handles: List[ExternalHandleResponse]
    detected_signals: List[DetectedSignalResponse]
    analysis: Optional[AnalysisResponse]


# === Endpoints ===


@router.post("/parse", response_model=ParseProfileResponse)
async def parse_profile(request: ParseProfileRequest):
    """Parse profile HTML and analyze for scam signals."""
    scraper = AFFScraper()  # Currently only AFF supported

    try:
        profile = scraper.parse_profile(request.html, request.url)
    except Exception as e:
        raise HTTPException(status_code=400, detail=f"Failed to parse profile: {e}") from e

    analyzer = ProfileAnalyzer()
    detected_signals = analyzer.analyze_profile(profile)
    analysis_result = analyzer.calculate_initial_p_scam(detected_signals)

    return ParseProfileResponse(
        profile=ProfileResponse(**build_profile_dict(profile)),
        detected_signals=[DetectedSignalResponse(**s) for s in build_signals_list(detected_signals)],
        analysis=AnalysisResponse(**build_analysis_dict(analysis_result)),
    )


@router.post("/analyze-text", response_model=AnalyzeTextResponse)
async def analyze_text(request: AnalyzeTextRequest):
    """
    Analyze text for external handles and scam indicators.

    Useful for analyzing bio text, chat messages, or other content
    without full profile HTML.
    """
    from anomalon_kernel.application.services.scrapers.aff_scraper import AFFProfile

    # Create a minimal profile with just the text
    scraper = AFFScraper()

    # Extract handles from text
    handles = scraper._extract_external_handles(
        username=None,
        headline=None,
        bio=request.text,
    )

    # Create a minimal profile for analysis
    profile = AFFProfile(
        username="unknown",
        bio_text=request.text,
    )
    profile.external_handles = handles

    # Analyze for signals
    analyzer = ProfileAnalyzer()
    detected_signals = analyzer.analyze_profile(profile)

    # Calculate P(scam) if signals detected
    analysis = None
    if detected_signals:
        analysis_result = analyzer.calculate_initial_p_scam(detected_signals)
        analysis = AnalysisResponse(
            p_scam=analysis_result["p_scam"],
            p_meeting=analysis_result["p_meeting"],
            percentage=analysis_result["percentage"],
            recommendation=analysis_result["recommendation"],
            signal_count=analysis_result["signal_count"],
        )

    return AnalyzeTextResponse(
        external_handles=[
            ExternalHandleResponse(
                platform=h.platform,
                handle=h.handle,
                source="text",
            )
            for h in handles
        ],
        detected_signals=[
            DetectedSignalResponse(
                signal_code=s.signal_code,
                weight=s.warfare_contextight,
                evidence=s.evidence,
                confidence=s.confidence,
            )
            for s in detected_signals
        ],
        analysis=analysis,
    )


@router.get("/platforms")
async def list_platforms():
    """List supported platforms for profile scraping."""
    return {
        "platforms": [
            {
                "code": "AFF",
                "name": "Adult Friend Finder",
                "status": "supported",
            },
            {
                "code": "TINDER",
                "name": "Tinder",
                "status": "planned",
            },
            {
                "code": "BUMBLE",
                "name": "Bumble",
                "status": "planned",
            },
        ]
    }


# === Profile Events ===


class LogEventRequest(BaseModel):
    """Request to log a profile event."""

    profile_id: int
    session_id: Optional[int] = None
    event_type: str  # liked, flirted, favorited, hotlisted, etc.
    event_label: Optional[str] = None
    notes: Optional[str] = None


class ProfileEventResponse(BaseModel):
    """Profile event response."""

    event_id: int
    profile_id: int
    session_id: Optional[int]
    event_type: str
    event_label: Optional[str]
    notes: Optional[str]
    logged_at: str


@router.post("/events", response_model=ProfileEventResponse)
async def log_profile_event(request: LogEventRequest, db: Session = Depends(get_scams_session)):
    """Log a simple tracking event for a profile (liked, favorited, etc.)."""
    from datetime import datetime

    from backend.models import ProfileEvent

    try:
        event = ProfileEvent(
            profile_id=request.profile_id,
            session_id=request.session_id,
            event_type=request.event_type,
            event_label=request.event_label,
            notes=request.notes,
            logged_at=datetime.utcnow(),
        )
        db.add(event)
        db.commit()
        db.refresh(event)

        return ProfileEventResponse(
            event_id=event.event_id,
            profile_id=event.profile_id,
            session_id=event.session_id,
            event_type=event.event_type,
            event_label=event.event_label,
            notes=event.notes,
            logged_at=event.logged_at.isoformat(),
        )
    except Exception as e:
        db.rollback()
        log.exception(f"Failed to log profile event for profile_id={request.profile_id}")
        raise HTTPException(status_code=500, detail="Failed to log event due to an internal error.") from e


@router.get("/events/{profile_id}", response_model=List[ProfileEventResponse])
async def get_profile_events(profile_id: int, db: Session = Depends(get_scams_session)):
    """Get all logged events for a profile."""
    from backend.models import ProfileEvent

    try:
        events = (
            db.query(ProfileEvent)
            .filter(ProfileEvent.profile_id == profile_id)
            .order_by(ProfileEvent.logged_at.desc())
            .all()
        )

        return [
            ProfileEventResponse(
                event_id=event.event_id,
                profile_id=event.profile_id,
                session_id=event.session_id,
                event_type=event.event_type,
                event_label=event.event_label,
                notes=event.notes,
                logged_at=event.logged_at.isoformat(),
            )
            for event in events
        ]
    except Exception as e:
        log.exception(f"Failed to retrieve profile events for profile_id={profile_id}")
        raise HTTPException(
            status_code=500, detail="Failed to retrieve profile events due to an internal error."
        ) from e


@router.patch("/{profile_id}/status")
async def update_profile_status(
    profile_id: int,
    status: str = Body(..., embed=True),
    notes: str = Body(None, embed=True),
    db: Session = Depends(get_scams_session),
):
    """Update profile status (active, inactive, deactivated) in both stpm and ops schemas."""
    from datetime import date

    from backend.models import OpsProfile, ScrapedProfile

    # Validate status
    valid_statuses = ["active", "inactive", "deactivated"]
    if status not in valid_statuses:
        raise HTTPException(status_code=400, detail=f"Invalid status. Must be one of: {', '.join(valid_statuses)}")

    # Update stpm.scraped_profiles
    profile = db.query(ScrapedProfile).filter(ScrapedProfile.profile_id == profile_id).first()

    if not profile:
        raise HTTPException(status_code=404, detail="Profile not found in stpm.scraped_profiles")

    # Update status in stpm.scraped_profiles
    old_status = profile.status
    profile.status = status
    status_changed_date = date.today()
    profile.status_changed_date = status_changed_date  # type: ignore

    # Update notes if provided
    if notes:
        profile.status_notes = notes

    # Also update ops.profiles if it exists
    ops_profile = db.query(OpsProfile).filter(OpsProfile.profile_id == profile_id).first()

    if ops_profile:
        ops_profile.status = status
        log.info("Updated status in both stpm.scraped_profiles and ops.profiles", extra={"profile_id": profile_id})
    else:
        log.debug(
            "Profile not found in ops.profiles, only updated stpm.scraped_profiles", extra={"profile_id": profile_id}
        )

    db.commit()
    db.refresh(profile)

    return {
        "success": True,
        "profile_id": profile_id,
        "old_status": old_status,
        "new_status": status,
        "status_changed_date": status_changed_date.isoformat(),
        "notes": profile.status_notes,
        "updated_ops_profile": ops_profile is not None,
    }


# === Profile Update Endpoint ===


class ProfileUpdateRequest(BaseModel):
    """Request to update profile fields."""

    last_seen_date: Optional[str] = Field(None, description="Last seen date (ISO format: YYYY-MM-DD)")
    notes: Optional[str] = Field(None, description="Profile notes")


class ProfileUpdateResponse(BaseModel):
    """Response from profile update."""

    profile_id: int
    last_seen_date: Optional[str]
    notes: Optional[str]
    updated_at: str


@router.patch("/{profile_id}")
async def update_profile(
    profile_id: int,
    updates: ProfileUpdateRequest,
    db: Session = Depends(get_scams_session),
):
    """
    Update profile fields including last_seen_date.

    This endpoint allows manual tracking of when a profile was last seen
    without re-scraping the profile page.
    """
    from backend.models import ScrapedProfile

    profile = db.query(ScrapedProfile).filter(ScrapedProfile.profile_id == profile_id).first()

    if not profile:
        raise HTTPException(status_code=404, detail="Profile not found")

    # Update last_seen_date if provided
    if updates.last_seen_date is not None:
        try:
            # Parse ISO date string to datetime
            profile.last_seen_date = datetime.fromisoformat(updates.last_seen_date)
        except ValueError as e:
            raise HTTPException(status_code=400, detail=f"Invalid date format. Use ISO format (YYYY-MM-DD): {e}") from e

    # Update notes if provided
    if updates.notes is not None:
        profile.notes = updates.notes

    db.commit()
    db.refresh(profile)

    return ProfileUpdateResponse(
        profile_id=profile.profile_id,
        last_seen_date=profile.last_seen_date.isoformat() if profile.last_seen_date else None,
        notes=profile.notes,
        updated_at=profile.updated_date.isoformat(),
    )


@router.get("/{profile_id}")
async def get_profile(
    profile_id: int,
    db: Session = Depends(get_scams_session),
):
    """Get profile details including last_seen_date."""
    from backend.models import ScrapedProfile

    profile = db.query(ScrapedProfile).filter(ScrapedProfile.profile_id == profile_id).first()

    if not profile:
        raise HTTPException(status_code=404, detail="Profile not found")

    return {
        "profile_id": profile.profile_id,
        "platform": profile.platform,
        "username": profile.username,
        "display_name": profile.display_name,
        "claimed_age": profile.claimed_age,
        "claimed_gender": profile.claimed_gender,
        "claimed_location": profile.claimed_location,
        "headline": profile.headline,
        "bio_text": profile.bio_text,
        "photo_count": profile.photo_count,
        "profile_url": profile.profile_url,
        "status": profile.status,
        "last_seen_date": profile.last_seen_date.isoformat() if profile.last_seen_date else None,
        "last_login_onsite_date": profile.last_login_onsite_date.isoformat()
        if profile.last_login_onsite_date
        else None,
        "scraped_date": profile.scraped_date.isoformat() if profile.scraped_date else None,
        "updated_date": profile.updated_date.isoformat() if profile.updated_date else None,
        "notes": profile.notes,
        "initial_p_scam": float(profile.initial_p_scam) if profile.initial_p_scam else None,
        "signal_count": profile.signal_count,
        "classification": profile.classification,
    }

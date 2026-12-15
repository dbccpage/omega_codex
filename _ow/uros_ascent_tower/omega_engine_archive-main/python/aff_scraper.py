"""
--- yaml
title: aff_scraper
file_name: aff_scraper.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/scrapers/aff_scraper.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Adult Friend Finder (AFF) Profile Scraper.

Parses AFF profile HTML and extracts relevant data for scam detection.
"""

import datetime
import logging
import re
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional

from bs4 import BeautifulSoup

_log = logging.getLogger(__name__)


@dataclass
class ExternalHandle:
    """External platform handle found in profile."""

    platform: str
    handle: str
    source: str  # Where it was found: 'username', 'bio', 'headline'


@dataclass
class AFFProfile:
    """Parsed AFF profile data."""

    # Core identity
    username: str
    display_name: Optional[str] = None

    # Demographics
    claimed_age: Optional[int] = None
    claimed_gender: Optional[str] = None
    claimed_location: Optional[str] = None
    marital_status: Optional[str] = None

    # Profile content
    headline: Optional[str] = None
    bio_text: Optional[str] = None
    looking_for: Optional[str] = None

    # Activity
    member_since: Optional[str] = None
    last_visit: Optional[str] = None
    profile_views: Optional[int] = None

    # Media
    photo_count: int = 0
    photo_urls: List[str] = field(default_factory=list)
    has_verified_photos: bool = False

    # External handles detected
    external_handles: List[ExternalHandle] = field(default_factory=list)

    # Metadata
    profile_url: Optional[str] = None
    scraped_at: datetime.datetime = field(default_factory=datetime.datetime.utcnow)
    raw_html: Optional[str] = None


class AFFScraper:
    """
    Parse AFF profile HTML and extract data.

    AFF profile pages have various CSS classes and structures.
    This scraper attempts to find data using multiple selector strategies.
    """

    # Patterns for detecting external platform handles
    # Note: Patterns require separator (: @ space) after platform name to avoid false positives
    TELEGRAM_PATTERNS = [
        r"telegram[:\s@]+(\w{2,})",  # telegram: handle or telegram @handle (min 2 chars)
        r"t\.me/(\w+)",
        r"@(\w+)\s*(?:on\s+)?telegram",
        r"tele\s*gram[:\s]+(\w{2,})",
        r"text\s*(?:me\s*)?(?:on\s+)?telegram[:\s]*@?(\w{2,})",
        r"dm\s*(?:me\s*)?(?:on\s+)?telegram[:\s]*@?(\w{2,})",
    ]

    WHATSAPP_PATTERNS = [
        r"whatsapp[:\s]*([+\d\s\-()]+)",
        r"wa\.me/(\d+)",
        r"whats\s*app[:\s]*([+\d\s\-()]+)",
    ]

    SNAPCHAT_PATTERNS = [
        r"snap(?:chat)?[:\s@]*(\w+)",
        r"sc[:\s@]+(\w+)",
    ]

    KIK_PATTERNS = [
        r"kik[:\s@]*(\w+)",
    ]

    # Patterns suggesting redirect in username
    USERNAME_REDIRECT_PATTERNS = [
        r"telegram",
        r"textmy",
        r"text\s*me",
        r"dmme",
        r"dm\s*me",
        r"whatsapp",
        r"snap",
        r"kik",
        r"addme",
    ]

    def parse_profile(self, html: str, url: Optional[str] = None) -> AFFProfile:
        """
        Parse AFF profile HTML and extract all relevant data.

        Supports both static HTML and React-rendered AFF pages.

        Args:
            html: Raw HTML of the profile page
            url: Optional URL of the profile

        Returns:
            AFFProfile with extracted data
        """
        soup = BeautifulSoup(html, "lxml")

        # Detect if this is React-rendered AFF (has profile2 links or data-component)
        is_react = bool(soup.find("a", href=re.compile(r"#/profile2/")) or soup.find(attrs={"data-component": True}))

        if is_react:
            return self._parse_react_profile(soup, html, url)
        else:
            return self._parse_static_profile(soup, html, url)

    def _parse_react_profile(self, soup: BeautifulSoup, html: str, url: Optional[str]) -> AFFProfile:
        """Parse React-rendered AFF profile HTML."""

        # Extract username from href="#/profile2/{username}" links
        username = None
        profile_link = soup.find("a", href=re.compile(r"#/profile2/(\w+)"))
        if profile_link:
            href = profile_link.get("href", "")
            if isinstance(href, str):
                match = re.search(r"#/profile2/(\w+)", href)
                if match:
                    username = match.group(1)

        # Create profile object
        profile = AFFProfile(
            username=username or "unknown",
            profile_url=url,
            raw_html=html,
        )

        # Extract ASL (Age/Sex/Location) from data-component="ASL"
        # Format: "37F • Loganville, GA"
        asl_element = soup.find(attrs={"data-component": "ASL"})
        if asl_element:
            asl_text = asl_element.get_text(strip=True)
            profile.claimed_age, profile.claimed_gender, profile.claimed_location = self._parse_asl(asl_text)

        # Extract details from grid layout (label: value pairs)
        details = self._extract_react_details(soup)

        # Apply extracted details
        if "Member Since" in details:
            profile.member_since = details["Member Since"]
        if "Last Visit" in details:
            profile.last_visit = details["Last Visit"]
        if "Gender" in details:
            profile.claimed_gender = self._extract_gender(details["Gender"])
        if "Looking For" in details:
            profile.looking_for = details["Looking For"]
        if "Location" in details:
            profile.claimed_location = details["Location"]
        if "Sexual Orientation" in details:
            profile.marital_status = details.get("Marital Status", details.get("Sexual Orientation"))
        if "Marital Status" in details:
            profile.marital_status = details["Marital Status"]
        if "Birthdate" in details:
            # Calculate age from birthdate if we don't have it yet
            if not profile.claimed_age:
                profile.claimed_age = self._age_from_birthdate(details["Birthdate"])

        # Extract headline - often in a prominent text area
        # Look for short text blocks that appear before the main bio
        headline_candidates = soup.find_all("div", class_=re.compile(r"text-lg|text-xl|font-semibold"))
        for candidate in headline_candidates:
            text = candidate.get_text(strip=True)
            if text and 20 < len(text) < 200:
                profile.headline = text
                break

        # Extract bio text from whitespace-pre-line divs
        bio_parts = []
        for div in soup.find_all("div", class_=re.compile(r"whitespace-pre-line|break-words")):
            text = div.get_text(strip=True)
            if text and len(text) > 30 and text not in bio_parts:
                bio_parts.append(text)

        # Also check for common bio containers
        for selector in ['[data-component="Essay"]', ".profile-essay", ".about-me"]:
            for el in soup.select(selector):
                text = el.get_text(strip=True)
                if text and text not in bio_parts:
                    bio_parts.append(text)

        profile.bio_text = " ".join(bio_parts) if bio_parts else None

        # If no headline found but we have bio, use first sentence
        if not profile.headline and profile.bio_text:
            first_sentence = profile.bio_text.split(".")[0]
            if len(first_sentence) < 200:
                profile.headline = first_sentence

        # Photos - look for various image patterns
        profile.photo_urls = self._extract_photos(soup)
        profile.photo_count = len(profile.photo_urls)
        profile.has_verified_photos = self._has_verified_photos(soup)

        # Extract external handles
        profile.external_handles = self._extract_external_handles(
            username=profile.username,
            headline=profile.headline,
            bio=profile.bio_text,
        )

        return profile

    def _parse_asl(self, asl_text: str) -> tuple:
        """
        Parse ASL string like "37F • Loganville, GA".

        Returns:
            Tuple of (age, gender, location)
        """
        age = None
        gender = None
        location = None

        if not asl_text:
            return age, gender, location

        # Split by bullet or similar separators
        parts = re.split(r"\s*[•·|]\s*", asl_text)

        for part in parts:
            part = part.strip()
            if not part:
                continue

            # Check for age+gender pattern like "37F" or "37 F"
            age_gender_match = re.match(r"^(\d{2})\s*([FfMm])", part)
            if age_gender_match:
                age = int(age_gender_match.group(1))
                gender_char = age_gender_match.group(2).upper()
                gender = "female" if gender_char == "F" else "male"
            # Check for location (contains comma or state abbreviation)
            elif "," in part or re.search(r"\b[A-Z]{2}\b", part):
                location = part

        return age, gender, location

    def _extract_react_details(self, soup: BeautifulSoup) -> Dict[str, str]:
        """
        Extract label: value pairs from React-rendered details grid.

        Looks for patterns like:
        <div>Member Since:</div>
        <div>November 18, 2025</div>
        """
        details = {}

        # Find all text nodes that look like labels (end with :)
        for element in soup.find_all(string=re.compile(r"^[A-Za-z\s]+:$")):
            label = element.strip().rstrip(":")
            parent = element.parent

            # Get the next sibling or next element
            if parent:
                # Try next sibling
                next_el = parent.find_next_sibling()
                if next_el:
                    value = next_el.get_text(strip=True)
                    if value and not value.endswith(":"):
                        details[label] = value
                        continue

                # Try parent's next sibling
                next_el = parent.parent.find_next_sibling() if parent.parent else None
                if next_el:
                    value = next_el.get_text(strip=True)
                    if value and not value.endswith(":"):
                        details[label] = value

        return details

    def _age_from_birthdate(self, birthdate_str: str) -> Optional[int]:
        """Calculate age from birthdate string like 'November 19, 1988'."""
        try:
            # Try common formats
            for fmt in ["%B %d, %Y", "%m/%d/%Y", "%Y-%m-%d"]:
                try:
                    birth = datetime.datetime.strptime(birthdate_str, fmt)
                    today = datetime.datetime.now()
                    age = today.year - birth.year
                    if (today.month, today.day) < (birth.month, birth.day):
                        age -= 1
                    if 18 <= age <= 99:
                        return age
                except ValueError:
                    continue
        except Exception as e:
            # Age parsing is best-effort; return None if any unexpected error occurs
            _log.debug("Age parsing failed: %s", e)
        return None

    def _parse_static_profile(self, soup: BeautifulSoup, html: str, url: Optional[str]) -> AFFProfile:
        """Parse traditional static HTML AFF profile."""
        # Extract username - try multiple selectors
        username = self._extract_username(soup)

        # Create profile object
        profile = AFFProfile(
            username=username or "unknown",
            profile_url=url,
            raw_html=html,
        )

        # Extract all fields
        profile.display_name = self._extract_text(
            soup,
            [
                ".profile-display-name",
                ".display-name",
                ".profile-name",
                "[data-display-name]",
                "h1.username",
            ],
        )

        # Age and gender (often combined like "33 F" or "33 years old, Female")
        age_gender_text = self._extract_text(
            soup,
            [
                ".profile-age",
                ".age-gender",
                ".user-age",
                ".member-age",
                "[data-age]",
            ],
        )
        if age_gender_text:
            profile.claimed_age = self._extract_age(age_gender_text)
            profile.claimed_gender = self._extract_gender(age_gender_text)

        # Location
        profile.claimed_location = self._extract_text(
            soup,
            [
                ".profile-location",
                ".location",
                ".user-location",
                ".member-location",
                "[data-location]",
            ],
        )

        # Marital status
        profile.marital_status = self._extract_text(
            soup,
            [
                ".marital-status",
                ".relationship-status",
                ".status",
            ],
        )

        # Headline/tagline
        profile.headline = self._extract_text(
            soup,
            [
                ".profile-headline",
                ".headline",
                ".tagline",
                ".intro-text",
            ],
        )

        # Bio/About text - combine multiple possible sections
        bio_parts = []
        for selector in [".bio", ".about-me", ".profile-essay", ".about", ".description", ".profile-text"]:
            elements = soup.select(selector)
            for el in elements:
                text = el.get_text(strip=True)
                if text and text not in bio_parts:
                    bio_parts.append(text)
        profile.bio_text = " ".join(bio_parts) if bio_parts else None

        # Looking for
        profile.looking_for = self._extract_text(
            soup,
            [
                ".looking-for",
                ".seeking",
                ".interests",
            ],
        )

        # Member since / Last visit
        profile.member_since = self._extract_text(
            soup,
            [
                ".member-since",
                ".join-date",
                ".joined",
            ],
        )
        profile.last_visit = self._extract_text(
            soup,
            [
                ".last-visit",
                ".last-online",
                ".last-active",
                ".online-status",
            ],
        )

        # Photos
        profile.photo_urls = self._extract_photos(soup)
        profile.photo_count = len(profile.photo_urls)
        profile.has_verified_photos = self._has_verified_photos(soup)

        # Extract external handles from all text content
        profile.external_handles = self._extract_external_handles(
            username=profile.username,
            headline=profile.headline,
            bio=profile.bio_text,
        )

        return profile

    def _extract_username(self, soup: BeautifulSoup) -> Optional[str]:
        """Extract username from profile."""
        # Try various selectors
        selectors = [
            ".profile-username",
            ".username",
            "[data-username]",
            ".member-name",
            "h1.name",
        ]

        for selector in selectors:
            el = soup.select_one(selector)
            if el:
                # Check for data attribute first
                username_attr = el.get("data-username")
                if username_attr and isinstance(username_attr, str):
                    return username_attr
                text = el.get_text(strip=True)
                if text:
                    return text

        # Try to extract from URL if present in page
        url_match = re.search(r"/p/member/view/(\w+)", str(soup))
        if url_match:
            return url_match.group(1)

        return None

    def _extract_text(self, soup: BeautifulSoup, selectors: List[str]) -> Optional[str]:
        """Extract text from first matching selector."""
        for selector in selectors:
            el = soup.select_one(selector)
            if el:
                text = el.get_text(strip=True)
                if text:
                    return text
        return None

    def _extract_age(self, text: str) -> Optional[int]:
        """Extract age from text like '33 F' or '33 years old'."""
        if not text:
            return None
        match = re.search(r"(\d{2})", text)
        if match:
            age = int(match.group(1))
            if 18 <= age <= 99:
                return age
        return None

    def _extract_gender(self, text: str) -> Optional[str]:
        """Extract gender from text."""
        if not text:
            return None
        text_lower = text.lower()
        if re.search(r"\b(female|woman|f)\b", text_lower):
            return "female"
        elif re.search(r"\b(male|man|m)\b", text_lower):
            return "male"
        elif re.search(r"\b(couple|pair)\b", text_lower):
            return "couple"
        return None

    def _extract_photos(self, soup: BeautifulSoup) -> List[str]:
        """Extract photo URLs from profile."""
        urls: List[str] = []

        # Try various image selectors
        selectors = [
            "img.profile-photo",
            "img.gallery-photo",
            ".photo-gallery img",
            ".profile-photos img",
            "img[data-src]",  # Lazy-loaded images
        ]

        for selector in selectors:
            for img in soup.select(selector):
                url = img.get("src") or img.get("data-src")
                if isinstance(url, str) and url not in urls and not url.endswith("placeholder"):
                    urls.append(url)

        return urls

    def _has_verified_photos(self, soup: BeautifulSoup) -> bool:
        """Check if profile has verified photos."""
        indicators = [
            ".verified-photo",
            ".photo-verified",
            '[data-verified="true"]',
            ".verification-badge",
        ]
        for selector in indicators:
            if soup.select_one(selector):
                return True
        return False

    def _find_handles_for_platform(
        self,
        text: str,
        source_name: str,
        platform: str,
        patterns: List[str],
        existing_handles: List[ExternalHandle],
    ) -> List[ExternalHandle]:
        """Find handles for a specific platform in text using O(1) deduplication."""
        seen = {(h.handle, h.platform) for h in existing_handles}
        found: List[ExternalHandle] = []

        for pattern in patterns:
            for match in re.finditer(pattern, text, re.IGNORECASE):
                handle = match.group(1).strip()
                if not handle or (handle, platform) in seen:
                    continue
                found.append(ExternalHandle(platform=platform, handle=handle, source=source_name))
                seen.add((handle, platform))

        return found

    def _check_username_redirect(self, username: str) -> Optional[ExternalHandle]:
        """Check if username suggests platform redirect."""
        username_lower = username.lower()
        for pattern in self.USERNAME_REDIRECT_PATTERNS:
            if re.search(pattern, username_lower, re.IGNORECASE):
                return ExternalHandle(platform="redirect_in_username", handle=username, source="username")
        return None

    def _extract_external_handles(
        self,
        username: Optional[str],
        headline: Optional[str],
        bio: Optional[str],
    ) -> List[ExternalHandle]:
        """Extract external platform handles from profile text."""
        handles: List[ExternalHandle] = []

        # Check username for redirect patterns
        if username:
            redirect_handle = self._check_username_redirect(username)
            if redirect_handle:
                handles.append(redirect_handle)

        # Platform patterns to search
        platform_patterns = [
            ("telegram", self.TELEGRAM_PATTERNS),
            ("whatsapp", self.WHATSAPP_PATTERNS),
            ("snapchat", self.SNAPCHAT_PATTERNS),
            ("kik", self.KIK_PATTERNS),
        ]

        # Search in all text fields
        for source_name, text in [("username", username), ("headline", headline), ("bio", bio)]:
            if not text:
                continue
            for platform, patterns in platform_patterns:
                handles.extend(self._find_handles_for_platform(text, source_name, platform, patterns, handles))

        return handles

    def to_dict(self, profile: AFFProfile) -> Dict[str, Any]:
        """Convert profile to dictionary for JSON serialization."""
        return {
            "username": profile.username,
            "display_name": profile.display_name,
            "claimed_age": profile.claimed_age,
            "claimed_gender": profile.claimed_gender,
            "claimed_location": profile.claimed_location,
            "marital_status": profile.marital_status,
            "headline": profile.headline,
            "bio_text": profile.bio_text,
            "looking_for": profile.looking_for,
            "member_since": profile.member_since,
            "last_visit": profile.last_visit,
            "photo_count": profile.photo_count,
            "photo_urls": profile.photo_urls,
            "has_verified_photos": profile.has_verified_photos,
            "external_handles": [
                {"platform": h.platform, "handle": h.handle, "source": h.source} for h in profile.external_handles
            ],
            "profile_url": profile.profile_url,
            "scraped_at": profile.scraped_at.isoformat(),
        }

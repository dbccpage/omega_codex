# Sprint 084-0 Human Action Guide

**For:** ooutwire
**Sprint:** 084-0 (Cleanup Sprint for Sprint 084 Action Items)
**Date:** 2026-02-01

---

## Overview

Stories 002-004 require human action. This guide provides all information needed to complete voiceover recording, audio/video synchronization, and platform uploads.

---

## STORY-084-0-002: Record Voiceover

**Points:** 2 | **Priority:** P2 | **Status:** HUMAN_ACTION_REQUIRED

### What to Record

Record narration for the following Manim-rendered videos from Sprint 084:

| Video | Duration | Location |
|-------|----------|----------|
| YouTube Long-Form | 5-15 min | `media/videos/triangle_rigidity/` |
| TikTok Short | 60 sec | `media/videos/tiktok_hook/` |
| Threads Video | 90-180 sec | `media/videos/threads_extended/` |
| Classwork Tutorial | 10-30 min | `media/videos/classwork_tutorial/` |

### Script Reference

The scene-by-scene script is in:
```
anomalon/triangles_distinction_to_everything/lesson_001/scenes.md
```

Key narrative points from the hook:
> "A square can wiggle. A triangle can't. That's not opinion—it's math.
> Three edges lock each other. Zero degrees of freedom. That's why bridges
> use triangles, and why spacetime itself is built from them."

### Recording Requirements

- **Format:** WAV or FLAC (lossless preferred for editing)
- **Sample rate:** 48kHz
- **Bit depth:** 24-bit
- **Environment:** Quiet room, minimal background noise
- **Style:** 3Blue1Brown conversational tone

### Output Location

Save audio files to:
```
media/audio/
├── youtube_longform.wav
├── tiktok_hook.wav
├── threads_extended.wav
└── classwork_tutorial.wav
```

### Acceptance Criteria

- [ ] Script from scenes.md reviewed
- [ ] Audio quality acceptable (clear, no background noise)
- [ ] Audio files saved to media/audio/

---

## STORY-084-0-003: Sync Audio/Video

**Points:** 2 | **Priority:** P2 | **Status:** HUMAN_ACTION_REQUIRED

### Software Options

- **DaVinci Resolve** (recommended, free)
- **CapCut** (mobile-friendly)
- **Adobe Premiere Pro**

### Sync Process

1. **Import** Manim-rendered video files from `media/videos/`
2. **Import** audio recordings from `media/audio/`
3. **Align** audio to visual transitions
4. **Verify** no audio/video drift (check at multiple timestamps)
5. **Add** background music (optional, keep subtle)
6. **Export** final videos

### Export Settings

| Platform | Resolution | FPS | Format | Aspect |
|----------|------------|-----|--------|--------|
| YouTube Long | 1920x1080 | 60 | MP4/H.264 | 16:9 |
| TikTok | 1080x1920 | 60 | MP4/H.264 | 9:16 |
| Threads | 1080x1920 | 60 | MP4/H.264 | 9:16 |
| Classwork | 1920x1080 | 60 | MP4/H.264 | 16:9 |

### Output Location

Save final videos to:
```
media/final/
├── youtube_triangle_rigidity.mp4
├── tiktok_triangle_hook.mp4
├── threads_triangle_extended.mp4
└── classwork_triangle_tutorial.mp4
```

### Acceptance Criteria

- [ ] Audio aligned with animation transitions
- [ ] Final export at 1080p60
- [ ] No audio/video drift

---

## STORY-084-0-004: Upload Videos

**Points:** 2 | **Priority:** P2 | **Status:** HUMAN_ACTION_REQUIRED

### YouTube Upload

**Video:** `media/final/youtube_triangle_rigidity.mp4`

**Metadata:**
- **Title:** "Why Triangles Never Wiggle | The Math of Rigidity"
- **Description:**
  ```
  A square can wiggle. A triangle can't. That's not opinion—it's math.

  In this video, we explore why triangles are the most fundamental
  rigid structure in nature, from bridge trusses to spacetime itself.

  Chapters:
  0:00 - Hook
  0:30 - What are degrees of freedom?
  2:30 - The geometric proof
  6:30 - Real-world applications
  10:00 - Why spacetime uses triangles

  #Mathematics #Physics #3Blue1Brown #Triangles #Engineering
  ```
- **Tags:** mathematics, physics, triangles, rigidity, engineering, 3blue1brown style, education
- **Playlist:** (create if needed: "Triangles: Distinction to Everything")

**Classwork Video:** `media/final/classwork_triangle_tutorial.mp4`
- Upload as **Unlisted** for student access
- Add to classwork playlist

### TikTok Upload

**Video:** `media/final/tiktok_triangle_hook.mp4`

**Caption:**
```
A square can wiggle. A triangle can't. That's not opinion—it's math. #Math #Physics #Engineering #LearnOnTikTok #Education #Science
```

**Hashtags:** #Math #Physics #Engineering #LearnOnTikTok #Education #Science #Triangles #STEM

### Threads Upload

**Video:** `media/final/threads_triangle_extended.mp4`

**Post text:**
```
Did you know that triangles are the only polygons that can't change shape without breaking?

This isn't just trivia—it's why:
- Bridges use triangular trusses
- Cranes use triangular frames
- Even spacetime itself is built from tetrahedra

A square has 1 degree of freedom (it can wobble into a rhombus).
A triangle has 0 degrees of freedom.

That's the mathematical foundation of structural engineering.
```

### Acceptance Criteria

- [ ] YouTube: Title, description, tags set
- [ ] TikTok: Vertical video, hashtags added
- [ ] Threads: Post with educational context

---

## Completion Checklist

When all three stories are done, mark them complete:

| Story | Status | Completed Date |
|-------|--------|----------------|
| STORY-084-0-002: Record voiceover | [ ] | |
| STORY-084-0-003: Sync audio/video | [ ] | |
| STORY-084-0-004: Upload videos | [ ] | |

---

## Notes

- Take your time with voiceover quality - this is the primary human-touch element
- TikTok and Threads can reuse content with minor adjustments
- The 3Blue1Brown style is conversational, not lecture-y
- Background music should be subtle if used at all

---

*Generated by Sprint 084-0 execution*

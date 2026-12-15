# BACKLOG

## OBJECTIVES

Sprint 137: The Kinetic Shift (Flow & Manifestation)
Goal: Deploy the first end-to-end Physics Lesson to verify the "Truth Refinery" and generate early telemetry/revenue data. Capacity: 13 points

[STORY-137-001] The "Axiom of Persistence" DB Migration (4 pts)
Mission: Physically move workflow_runs, workflow_instances, and workflow_steps from the sdlc database to the orchestration database.

Hardening: Update PostgresContext to support a secondary connection for orchestration.

Requirement: No more "dropping things." The Cartographer must report a Congruence Score of 1.0 for the move.

[STORY-137-002] Pilot Physics Lesson: "The Noether Invariant" (5 pts)
Mission: Generate a 5-minute educational module on Noether’s Theorem (connecting physics to our system's "Symmetry Breaking").

The Loop: 1. Monkey: Drafts the lesson script and generates descriptive image prompts for Gemini. 2. Jester: Attacks the physics logic and the image prompts for potential hallucinations. 3. Gemini Image Integration: The engine calls the Gemini API to generate 3 diagrams (e.g., a Bloch sphere rotation, a symmetry field). 4. ElevenLabs Integration: The script is pushed to ElevenLabs using your voice clone for the narration.

Acceptance: A single .mp4 or folder containing the synthesized lesson, images, and audio.

[STORY-137-003] The "Silence Protocol" and Safe Deserialization (3 pts)
Mission: Enforce the [LOGGING] and [INTEGRITY] rules globally.

Action: Replace all raw json.loads() calls in the kernel with Pydantic models to stop the dictionary overflow/hallucination issue.

Silence: Apply the @ΛΩ marker to the EducationEngine to ensure intermediate "vibe-code" chatter doesn't pollute the final lesson output.

[STORY-137-004] News Engine Seed (1 pt)
Mission: Scale the scraper_engine to hit the first 1000-URL cluster to provide "raw material" for next week’s lessons.
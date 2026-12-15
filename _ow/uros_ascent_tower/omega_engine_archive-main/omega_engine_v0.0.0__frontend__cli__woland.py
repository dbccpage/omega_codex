"""
--- yaml
title: woland_cli
file_name: woland_cli.py
file_location: ~/anomalon/anomalon_kernel/ui/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import asyncio
import sys
from pathlib import Path

# Load environment variables
try:
    from dotenv import load_dotenv
    # Load from repo root (3 levels up from this file)
    env_path = Path(__file__).parents[3] / ".env"
    load_dotenv(env_path)
except ImportError:
    pass

# Retinue Engine (Live Adversarial Audit)
from anomalon_kernel.omega_py.omega_engine.python.retinue.character_invoker import CharacterInvoker
from anomalon_kernel.omega_py.omega_engine.python.retinue.model_router import ModelRouter
from anomalon_kernel.omega_py.omega_engine.python.retinue.orchestrator import RetinueOrchestrator
from anomalon_kernel.omega_py.omega_engine.python.retinue.scenarios import get_cast, get_scenario
from anomalon_kernel.omega_py.omega_engine.python.retinue.target_selector import from_goo, from_paths
from anomalon_kernel.omega_py.omega_engine.python.retinue.types import CharacterTurn
from anomalon_kernel.domain.invariants.cosmology import CosmicTier

# Infrastructure
from anomalon_kernel.infrastructure.logging.configure import configure_logging

# Audio Pipeline (Sprint 158 / SAGA-005)
from anomalon_kernel.frontend.ui.audio_player import CliAudioPlayer
from anomalon_kernel.frontend.ui.audio_synthesizer import AudioSynthesizer
from anomalon_kernel.frontend.ui.cli_presenter import CliPresenter

# Story Engine (Sprint 157 / SAGA-005)
from anomalon_kernel.frontend.ui.dialogue_generator import GOO_INVENTORY, DialogueGenerator
from anomalon_kernel.frontend.ui.elevenlabs_script import ElevenLabsScriptExporter
from anomalon_kernel.frontend.ui.novella_writer import NovellaWriter

# Prompts / Roles (Source of Truth)
# We dynamically inject the hidden .prompts directory to import the system prompts
try:
    prompts_path = Path(__file__).resolve().parent.parent.parent / ".prompts"
    if str(prompts_path) not in sys.path:
        sys.path.insert(0, str(prompts_path))
    from wolands_retinue import (  # type: ignore
        ANOMALON_SYSTEM_PROMPT,
        GOD_SYSTEM_PROMPT,
        HELLA_SYSTEM_PROMPT,
        JESTER_SYSTEM_PROMPT,
        KOROVIEV_SYSTEM_PROMPT,
        MARGARITA_SYSTEM_PROMPT,
        MASTER_SYSTEM_PROMPT,
        MONKEY_SYSTEM_PROMPT,
        WOLAND_SYSTEM_PROMPT,
        YESHUA_SYSTEM_PROMPT,
    )
except ImportError as e:
    # Recover gracefully if prompts match missing (for perceive/classify commands)
    from unittest.mock import MagicMock
    print(f"WARNING: Could not import prompts: {e}")
    ANOMALON_SYSTEM_PROMPT = "SYSTEM_PROMPT_STUB"
    GOD_SYSTEM_PROMPT = "SYSTEM_PROMPT_STUB"
    HELLA_SYSTEM_PROMPT = "SYSTEM_PROMPT_STUB"
    JESTER_SYSTEM_PROMPT = "SYSTEM_PROMPT_STUB"
    KOROVIEV_SYSTEM_PROMPT = "SYSTEM_PROMPT_STUB"
    MARGARITA_SYSTEM_PROMPT = "SYSTEM_PROMPT_STUB"
    MASTER_SYSTEM_PROMPT = "SYSTEM_PROMPT_STUB"
    MONKEY_SYSTEM_PROMPT = "SYSTEM_PROMPT_STUB"
    WOLAND_SYSTEM_PROMPT = "SYSTEM_PROMPT_STUB"
    YESHUA_SYSTEM_PROMPT = "SYSTEM_PROMPT_STUB"

# Governance Engines
from anomalon_kernel.omega_py.omega_engine.python.omega_engine import OmegaEngine as OmegaHunterEngine
# from anomalon_kernel.omega_py.omega_engine.python.war import WarEngine # Deprecated/Absorbed by Omega
from anomalon_kernel.domain.agents.woland import Woland
from anomalon_kernel.domain.governance import OmegaWitness

# Configure Kernel Logging (Law 6: No Print)
configure_logging(json_output=False, log_level="INFO")


def _run_governance(presenter: CliPresenter) -> None:
    """Execute the Sovereign Governance Protocol."""
    presenter.heading("The Sovereign Governance: Omega Scan")

    # 1. Run Omega Hunter
    hunter = OmegaHunterEngine()
    result = hunter.process({})

    if not result.success:
         presenter.error(f"Omega Hunter Failed: {result.output}")
         sys.exit(1)

    # 2. Rehydrate Witness
    # The output is a dict, need to parse back to Pydantic if not already
    witness_data = result.output
    if isinstance(witness_data, dict):
        witness = OmegaWitness.parse_obj(witness_data)
    else:
        witness = witness_data

    presenter.info(f"Scan Hardness: {witness.hardness_score}/10")
    presenter.info(f"Tears Detected: {len(witness.tears)}")

    # 3. Invoke Woland
    # We mock dependencies not needed for this specific ritual
    # war = WarEngine()
    woland = Woland(news_refinery=None, job_hunt=None, war=None)

    # 4. The Verdict
    verdict = asyncio.run(woland.review_governance(witness))

    if verdict.is_ok:
        presenter.success(f"Verdict: {verdict.unwrap()}")
    else:
        presenter.error(f"Verdict: {verdict.unwrap_err()}")
        presenter.warning("The Sovereign demands correction.")
        # We generally do not exit(1) here as it's a governance report, not a crash

    # Print critical tears
    criticals = [t for t in witness.tears if t.severity == "CRITICAL"]
    if criticals:
        presenter.warning(f"Displaying {min(5, len(criticals))} of {len(criticals)} Critical Tears:")
        for t in criticals[:5]:
             presenter.warning(f"  - {t.tear_type} @ {t.location}: {t.evidence[:100]}...")


def _run_crystallize(presenter: CliPresenter, *, audio: bool = False) -> None:
    """Story Engine: generate novella + ElevenLabs script from Goo inventory."""
    presenter.heading("The Diamond Press: Crystallization Run")

    generator = DialogueGenerator()
    writer = NovellaWriter()
    exporter = ElevenLabsScriptExporter()

    # Generate the opening scene from Goo inventory
    scene = generator.from_crystallize(list(GOO_INVENTORY))
    writer.append_scene(scene)

    # Output paths
    output_dir = Path("anomalon_kernel/.woland/.diamond_press")
    output_dir.mkdir(parents=True, exist_ok=True)

    novella_path = writer.write_to_file(output_dir / "NOVELLA_SAGA_005.md")
    presenter.success(f"Novella: {novella_path}")

    script_path = exporter.write_json([scene], output_dir / "elevenlabs_script.json")
    presenter.success(f"ElevenLabs script: {script_path}")

    # Sprint 158 / STORY-158-005: audio synthesis and playback
    if audio:
        audio_dir = output_dir / "audio"
        synthesizer = AudioSynthesizer()
        player = CliAudioPlayer()

        manifest = asyncio.run(synthesizer.synthesize_scene(scene, audio_dir))
        if manifest.synthesized:
            synthesized_count = sum(1 for e in manifest.entries if e.synthesized)
            presenter.success(f"Audio: {synthesized_count} lines synthesized to {audio_dir}")
            result = asyncio.run(player.play_manifest(manifest))
            if result.played:
                presenter.success(f"Playback: {result.lines_played}/{result.lines_total} lines")
            elif result.reason == "no_player":
                presenter.warning("No audio player found; MP3 files written but not played")
        else:
            presenter.warning("Audio synthesis skipped (API key missing or all lines failed)")

    presenter.info(f"Scenes: {writer.scene_count} | Goo files: {len(GOO_INVENTORY)}")
    presenter.success("Manuscripts don't burn.")


def _safe_text(text: str) -> str:
    """Replace non-ASCII characters that break Windows cp1252 stdout."""
    return text.encode("ascii", errors="replace").decode("ascii")


def _on_turn(presenter: CliPresenter, turn: CharacterTurn) -> None:
    """Live output callback for the retinue orchestrator."""
    tier = CosmicTier(turn.tier)
    presenter.heading(f"[{tier.persona}] {turn.character} -- {turn.phase}")
    # Show truncated response (sanitized for Windows terminal encoding)
    preview = turn.raw_response[:800] if turn.raw_response else "(silence)"
    presenter.info(_safe_text(preview))
    if turn.latch_results:
        for name, result in turn.latch_results.items():
            marker = "PASS" if result == "pass" else "FAIL"
            presenter.info(f"  {marker} {name}")
    if turn.error:
        presenter.warning(f"  Error: {_safe_text(turn.error)}")


def _run_unleash(
    presenter: CliPresenter,
    targets: list[str] | None,
    cast_size: int | None,
    scenario_key: str | None,
    *,
    prompt: str | None = None,
    audio: bool = False,
    novella_only: bool = False,
    **kwargs,
) -> None:
    """Live adversarial audit: run the retinue against target files."""
    presenter.heading("Unleashing Woland's Retinue")
    if prompt:
        presenter.info(f"Prompt: {prompt}")

    # 1. Load targets
    if targets:
        expanded_targets = []
        for t in targets:
            path = Path(t)
            if path.is_dir():
                # Recursively find all python files
                py_files = list(path.rglob("*.py"))
                expanded_targets.extend(str(p) for p in py_files)
            else:
                expanded_targets.append(t)

        target_result = from_paths(expanded_targets)
    else:
        target_result = from_goo()

    if target_result.is_err:
        presenter.error(f"Target selection failed: {target_result.unwrap_err()}")
        sys.exit(1)

    audit_targets = target_result.unwrap()
    presenter.info(f"Targets: {len(audit_targets)} files")
    for t in audit_targets:
        presenter.info(f"  - {t.file_path} ({t.selection_reason})")

    # 2. Resolve scenario and cast
    scenario = get_scenario(scenario_key)
    if scenario:
        presenter.info(f"Scenario: {scenario.name}")
        presenter.info(f"  {scenario.description}")
        cast = tuple(scenario.cast)
    elif kwargs.get("character"):
        # Single character invocation
        char_input = kwargs["character"].lower()

        # Character Aliases (User Face -> CosmicTier Name)
        aliases = {
            "monkey": "behemoth",
            "jester": "azazello",
            "master": "the_pit",
            "creator": "the_pit",
            "gatekeeper": "hella",
            "interpreter": "koroviev",
            "hitman": "azazello",
            "sovereign": "woland",
            "soul": "margarita",
            "truth": "yeshua",
        }

        # Resolve alias if present, otherwise use input
        tier_name = aliases.get(char_input, char_input).upper()

        try:
            tier = CosmicTier[tier_name]
            # (Name, Tier, Phase)
            # Use original input name for display if it was an alias
            display_name = char_input.capitalize() if char_input in aliases else tier.persona
            cast = ((display_name, tier, "SOLO_INVOCATION"),)
        except KeyError:
            presenter.error(f"Unknown character tier: {tier_name} (from input '{char_input}')")
            sys.exit(1)
    else:
        cast = get_cast(cast_size)

    presenter.info(f"Cast: {len(cast)} characters")
    for name, tier, phase in cast:
        presenter.info(f"  T{tier.value} [{tier.persona}] {name} -- {phase}")

    # 3. Create router and invoker
    router = ModelRouter()
    invoker = CharacterInvoker(router, prompt=prompt)

    # 4. Create orchestrator with live callback
    orchestrator = RetinueOrchestrator(
        invoker,
        cast=cast,
        on_turn=lambda turn: _on_turn(presenter, turn),
    )

    # 5. Run the audit
    presenter.heading("The Performance Begins")
    result = orchestrator.run_audit(audit_targets, scenario=scenario)
    router.close()

    if result.is_err:
        presenter.error(f"Audit failed: {result.unwrap_err()}")
        sys.exit(1)

    session = result.unwrap()

    # 6. Summary
    presenter.heading("The Performance Concludes")
    presenter.info(f"Session: {session.session_id}")
    presenter.info(f"Turns: {len(session.turns)}")
    presenter.info(f"Tokens: {session.total_tokens}")
    presenter.info(f"Cost: ${session.total_cost_usd:.4f}")
    presenter.info(f"Output: {session.session_dir}")
    if session.escalations:
        presenter.warning(f"Escalations: {len(session.escalations)}")
        for esc in session.escalations:
            presenter.warning(f"  - {esc.originating_character}: {esc.question}")
            presenter.info(f"    Prompt: {esc.prompt_path}")

    # 7. Optional audio
    if audio and not novella_only:
        from anomalon_kernel.omega_py.omega_engine.retinue.scene_converter import turn_to_scene
        from anomalon_kernel.omega_py.omega_engine.retinue.types import AuditTarget as AT

        audio_dir = Path(session.session_dir) / "audio"
        synthesizer = AudioSynthesizer()
        player = CliAudioPlayer()

        target_map = {t.file_path: t for t in audit_targets}
        for turn in session.turns:
            target = target_map.get(
                turn.target_file,
                AT(file_path=turn.target_file, content="", selection_reason="unknown"),
            )
            scene = turn_to_scene(turn, target)
            manifest = asyncio.run(synthesizer.synthesize_scene(scene, audio_dir))
            if manifest.synthesized:
                asyncio.run(player.play_manifest(manifest))

    presenter.success("Manuscripts don't burn.")




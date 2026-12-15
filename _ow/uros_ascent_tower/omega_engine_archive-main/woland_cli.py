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

import argparse
import asyncio
import sys
import uuid
from datetime import datetime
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
from anomalon_kernel.omega_py.omega_engine.retinue.character_invoker import CharacterInvoker
from anomalon_kernel.omega_py.omega_engine.retinue.model_router import ModelRouter
from anomalon_kernel.omega_py.omega_engine.retinue.orchestrator import RetinueOrchestrator
from anomalon_kernel.omega_py.omega_engine.retinue.scenarios import SCENARIOS, get_cast, get_scenario
from anomalon_kernel.omega_py.omega_engine.retinue.target_selector import from_goo, from_paths
from anomalon_kernel.omega_py.omega_engine.retinue.types import CharacterTurn
from anomalon_kernel.domain.invariants.cosmology import CosmicTier

# Infrastructure
from anomalon_kernel.infrastructure.logging.logging_config import configure_logging, get_logger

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
    print(f"FATAL: Could not import prompts from {prompts_path}: {e}")  # noqa: T201
    sys.exit(1)

# Governance Engines
from anomalon_kernel.application.services.behemoth import BehemothEngine
from anomalon_kernel.omega_py.omega_engine._core import OmegaEngine as OmegaHunterEngine
from anomalon_kernel.application.services.warfare_context import WarEngine
from anomalon_kernel.domain.agents.woland import Woland
from anomalon_kernel.domain.governance import OmegaWitness

# Configure Kernel Logging (Law 6: No Print)
configure_logging(json_output=False, level="INFO")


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
    war = WarEngine()
    woland = Woland(news_refinery=None, job_hunt=None, war=war)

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


def main() -> None:
    # 1. Initialize Presenter (T1/T5 Interface)
    logger = get_logger("woland_cli")
    presenter = CliPresenter(logger)

    # 2. Parse Sovereign Command
    parser = argparse.ArgumentParser(description="Project:WOLAND - The Diamond Press")
    parser.add_argument("-S", "--sprint", type=str, required=False, help="Sprint ID (optional)")
    parser.add_argument(
        "-s",
        "--stage",
        type=str,
        choices=["pond", "ball", "margarita", "master"],
        default="pond",
        help="The Stage of the Theater",
    )
    parser.add_argument("-p", "--prompt", type=str, required=False, help="The Master Query / Prompt")
    parser.add_argument(
        "--crystallize",
        action="store_true",
        default=False,
        help="Run the Diamond Press: generate novella + ElevenLabs script from Goo inventory",
    )
    parser.add_argument(
        "--audio",
        action="store_true",
        default=False,
        help="Synthesize and play dialogue audio (requires --crystallize and ElevenLabs API key)",
    )
    # Retinue Engine: --unleash mode
    parser.add_argument(
        "--unleash",
        action="store_true",
        default=False,
        help="Unleash the retinue: live adversarial code audit with LLM-powered characters",
    )
    parser.add_argument(
        "-C",
        "--cast",
        type=int,
        choices=[1, 3, 4, 6],
        default=None,
        help="Cast size preset: 1 (Hella only, Ollama Qwen 0.5B), 3 (core trio), 4 (core quad), 6 (inner circle), or default (all 10)",
    )
    parser.add_argument(
        "--targets",
        nargs="+",
        type=str,
        default=None,
        help="Files to audit (default: GOO_INVENTORY)",
    )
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

    # Allow both tier names and aliases in the choices
    tier_names = [t.name.lower() for t in CosmicTier if t != CosmicTier.ANOMALON]
    valid_choices = sorted(list(set(tier_names + list(aliases.keys()))))

    parser.add_argument(
        "--character",
        type=str,
        choices=valid_choices,
        help="Invoke a specific character (e.g. 'monkey', 'jester', 'master')",
    )
    parser.add_argument(
        "--scenario",
        type=str,
        choices=list(SCENARIOS.keys()),
        default=None,
        help="Enact a specific novel scene scenario",
    )
    parser.add_argument(
        "--novella-only",
        action="store_true",
        default=False,
        help="Skip audio, just produce markdown novella",
    )

    parser.add_argument(
        "--governance",
        action="store_true",
        default=False,
        help="Execute the Sovereign Governance Protocol (Epic 006/007)",
    )

    parser.add_argument(
        "--burn",
        nargs="+",
        type=str,
        default=None,
        help="The Primus Stove: Incinerate 'Goo' (redundant code)",
    )

    args = parser.parse_args()
    sprint_id = args.sprint
    stage = args.stage
    query = args.prompt

    # Governance Mode
    if args.governance:
        _run_governance(presenter)
        return

    # Primus Stove Mode
    if args.burn:
        presenter.heading("The Primus Stove")
        behemoth = BehemothEngine()
        for target in args.burn:
             path = Path(target)
             if asyncio.run(behemoth.burn_goo(path)):
                 presenter.success(f"Incinerated: {target}")
             else:
                 presenter.error(f"Failed to burn: {target}")
        return

    # Retinue Engine: --unleash mode
    if args.unleash:
        _run_unleash(
            presenter,
            args.targets,
            args.cast,
            args.scenario,
            prompt=query,
            audio=args.audio,
            novella_only=args.novella_only,
            character=args.character,
        )
        return

    # Story Engine: --crystallize mode (Sprint 157 / SAGA-005)
    if args.crystallize:
        _run_crystallize(presenter, audio=args.audio)
        return

    if not query:
        presenter.error("--prompt is required (or use --crystallize or --unleash)")
        sys.exit(1)

    timestamp = datetime.now().strftime("%Y_%m_%d")
    unique_id = uuid.uuid4().hex[:8]

    # 3. Announce Protocol & Determine Stage
    if sprint_id:
        presenter.heading(f"Project:WOLAND - Sprint {sprint_id}")
        base_dir = Path(f"anomalon_kernel/.sprints/{sprint_id}/diamond_pattern")
    else:
        # The Sovereign Distribution (Stage Mapping)
        if stage == "pond":
            # Patriarch's Ponds: Unverified Inception
            presenter.heading("Stage 1: Patriarch's Ponds (Unverified Inception)")
            dir_name = f"anushka_spilled_the_oil_{timestamp}_{unique_id}"
            base_dir = Path(f"anomalon_kernel/.woland/.patriarchs_ponds/{dir_name}")

        elif stage == "ball":
            # The Great Ball of Satan: Adversarial Pruning
            presenter.heading("Stage 2: The Great Ball of Satan (Adversarial Pruning)")
            dir_name = f"great_the_damned_{timestamp}_{unique_id}"
            base_dir = Path(f"anomalon_kernel/.woland/.the_great_ball_of_satan/{dir_name}")

        elif stage == "margarita":
            # She Who Knows Knows: Context Anchoring
            presenter.heading("Stage 3: She Who Knows Knows (Context Anchoring)")
            dir_name = f"hi_satan_its_me_margarita_{timestamp}_{unique_id}"
            base_dir = Path(f"anomalon_kernel/.woland/.she_who_knows_knows/{dir_name}")

        elif stage == "master":
            # Manuscripts Don't Burn: Final Crystallization
            presenter.heading("Stage 4: Manuscripts Don't Burn (Crystallization)")
            dir_name = f"manuscripts_dont_burn_{timestamp}_{unique_id}"
            base_dir = Path(f"anomalon_kernel/.woland/.the_master_and_woland/{dir_name}")

        else:
            # Fallback
            base_dir = Path(f"anomalon_kernel/.woland/.patriarchs_ponds/fallback_{unique_id}")

    presenter.info(f"Query: {query}")

    # 4. Dimension Checks (Filesystem)
    try:
        base_dir.mkdir(parents=True, exist_ok=True)
        presenter.success(f"Substrate Secured: {base_dir}")
    except Exception as e:
        presenter.error("Substrate Failure", error=e)
        sys.exit(1)

    # 5. Summon Retinue (T0-T9)
    # The files contain the System Prompt (Role) and the Query check.

    files = {
        "master.md": f"{MASTER_SYSTEM_PROMPT}\n\n---\n**Query:** {query}\n\n## Crystallization (Code)\n",
        "hella.md": f"{HELLA_SYSTEM_PROMPT}\n\n---\n**Query:** {query}\n\n## Input Filter\n",
        "monkey.md": f"{MONKEY_SYSTEM_PROMPT}\n\n---\n**Query:** {query}\n\n## Chaos Draft\n",
        "koroviev.md": f"{KOROVIEV_SYSTEM_PROMPT}\n\n---\n**Query:** {query}\n\n## Translation\n",
        "jester.md": f"{JESTER_SYSTEM_PROMPT}\n\n---\n**Query:** {query}\n\n## Execution/Attack\n",
        "woland.md": f"""{WOLAND_SYSTEM_PROMPT}

---
**Query:** {query}
**Stage:** {stage}

## Model Routing (The Sovereign Squeeze)
| Tier | Character | Model | Mandate |
|---|---|---|---|
| T1 | Hella | Ollama / GPT-4o-mini | Vampire Speed (Filter) |
| T2 | Monkey | Claude 3.5 Sonnet / GPT-4o | High Entropy (Expand) |
| T3 | Koroviev | Cerebras (Llama 3 70B) | Velocity (Translate) |
| T4 | Jester | Claude 3.5 Sonnet | Adversarial (Prune) |
| T5 | Woland | Gemini 1.5 Pro | The Bridge (Orchestrate) |
| T6 | Margarita | Gemini 1.5 Pro | Context (Map) |
| T7 | Yeshua | OpenAI o1 / Opus | Truth (Verify) |
| T0 | Master | Claude 3.5 Sonnet | Crystallization (Code) |

## Retinue Vectors
* [T0: Master](./master.md)
* [T1: Hella](./hella.md)
* [T2: Monkey](./monkey.md)
* [T3: Koroviev](./koroviev.md)
* [T4: Jester](./jester.md)
* **T5: Woland** (You are here)
* [T6: Margarita](./margarita.md)
* [T7: Yeshua](./yeshua.md)
* [T8: God](./god.md)
* [T9: Anomalon](./anomalon.md)

## Synthesis
""",
        "margarita.md": f"{MARGARITA_SYSTEM_PROMPT}\n\n---\n**Query:** {query}\n\n## Context Map\n",
        "yeshua.md": f"{YESHUA_SYSTEM_PROMPT}\n\n---\n**Query:** {query}\n\n## Verification\n",
        "god.md": f"{GOD_SYSTEM_PROMPT}\n\n---\n**Query:** {query}\n\n## The Silence\n",
        "anomalon.md": f"{ANOMALON_SYSTEM_PROMPT}\n\n---\n**Query:** {query}\n\n## Emergence\n",
    }

    created_count = 0
    for filename, content in files.items():
        file_path = base_dir / filename
        if not file_path.exists():
            with open(file_path, "w", encoding="utf-8") as f:
                f.write(content)
            presenter.info(f"Summoned: {filename}")
            created_count += 1
        else:
            presenter.warning(f"Already Manifested: {filename}")

    # 6. Final Verdict
    if created_count > 0:
        presenter.success(f"Hierarchy Assembled. {created_count} entities active.")
    else:
        presenter.info("The Court is already in session.")


if __name__ == "__main__":
    main()

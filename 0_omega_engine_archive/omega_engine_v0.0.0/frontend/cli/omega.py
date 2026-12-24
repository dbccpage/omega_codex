"""
--- yaml
id: CLI-007
title: omega_cli
file_name: omega.py
file_location: anomalon_kernel/interfaces/cli/
status: Tier 1
substrate: Python
---
Omega CLI Module.
Routes commands to the Omega Engine (T017) for Perception and Classification.
"""
from pathlib import Path
import json

# Import OmegaEngine and helper function directly
from anomalon_kernel.omega_py.omega_engine.python.omega_engine import OmegaEngine, compute_prompt_geometry, InvariantSeverity
from anomalon_kernel.frontend.ui.cli_presenter import CliPresenter

def _run_perceive(presenter: CliPresenter, args) -> None:
    """Run Omega Perception on a prompt."""
    prompt = args.prompt
    
    # Handle --file argument
    if hasattr(args, 'file') and args.file:
        try:
            file_path = Path(args.file)
            if not file_path.exists():
                presenter.error(f"File not found: {file_path}")
                return
            prompt = file_path.read_text(encoding="utf-8")
            if not args.json:
                presenter.info(f"Loaded prompt from {file_path.name}")
        except Exception as e:
            presenter.error(f"Failed to read file: {e}")
            return

    if not prompt:
        presenter.error("No prompt provided. Use 'perceive \"text\"' or 'perceive --file path'")
        return

    try:
        # Use compute_prompt_geometry from omega_engine
        geo = compute_prompt_geometry(prompt)

        if args.json:
            data = {
                "prompt_preview": prompt[:100] + "..." if len(prompt) > 100 else prompt,
                "geometry": {
                    "morphism_type": geo.morphism_type,
                    "prompt_class": geo.prompt_class,
                    "entropy": round(geo.entropy, 4),
                    "coherence": round(geo.coherence, 4),
                    "intent_clarity": round(geo.intent_clarity, 4),
                    "decidability": getattr(geo, "decidability", 0.0), # Optional field
                    "is_crystal": getattr(geo, "is_crystal", False), # Optional field
                    "status": getattr(geo, "status", "Goo"),
                }
            }
            # Print raw JSON for piping
            print(json.dumps(data, indent=2))
        else:
            presenter.heading("Omega Perception Geometry")
            presenter.info(f"Class: {geo.prompt_class.upper()}")
            presenter.info(f"Morphism: {geo.morphism_type}")
            presenter.info(f"Entropy: {geo.entropy:.4f}")
            presenter.info(f"Coherence: {geo.coherence:.4f}")
            presenter.info(f"Intent Clarity: {geo.intent_clarity:.4f}")
            
            # Advice based on geometry
            if geo.entropy > 0.7:
                presenter.warning("High Entropy: Prompt is noisy. Simplify.")
            if geo.coherence < 0.4:
                presenter.warning("Low Coherence: Add structure (Markdown, Lists).")
            if geo.intent_clarity < 0.5:
                presenter.warning("Unclear Intent: Add explicit ROLE/OBJECTIVE.")
            if getattr(geo, "status", "Goo") == "Crystal":
                presenter.success("Status: CRYSTAL (Invariant)")
            elif getattr(geo, "status", "Goo") == "Goo":
                 presenter.info("Status: Goo (Needs Refinement)")

    except Exception as e:
        presenter.error(f"Perception failed: {e}")

def _run_classify(presenter: CliPresenter, args) -> None:
    """Run Omega Classification (Judge the codebase)."""
    target = Path(args.path) if hasattr(args, 'path') and args.path else Path(".")
    
    presenter.heading(f"Omega Judge: Classifying {target}")
    
    engine = OmegaEngine(target)
    result = engine.classify()
    
    if args.json:
        print(json.dumps(result.to_dict(), indent=2))
    else:
        if result.verdict.value == "diamond":
            presenter.success(f"Verdict: DIAMOND ({result.files_scanned} files)")
        elif result.verdict.value == "coal":
            presenter.error(f"Verdict: COAL ({result.violations.__len__()} violations)")
        else:
            presenter.warning(f"Verdict: GOO (Needs refinement)")
            
        if result.violations:
            presenter.heading("Top Violations")
            for v in result.violations[:10]:
                presenter.warning(f"[{v.severity.value}] {v.rule_id}: {v.message} ({Path(v.file_path).name}:{v.line})")


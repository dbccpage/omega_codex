"""courage CLI — the thin dumb shell.

Zero computation. Messenger only. Sends questions → Tower → answers back.
"""

import json
import re
import sys
from pathlib import Path

# Lazy imports — heavy modules load only when their command runs


USAGE = """\
Omega Engine — Subobject Classifier (Ω)

Usage:
    python -m courage <command> [flags]

Commands:
    crystallize [--execute]      Autopoietic cycle (dry-run by default)
    stamp [--execute] [--md|--rs|--atp]  Stamp sovereign headers
    normalize [--dry-run] [--file F]     Normalize prep_area → headed markdown
    ingest [--dry-run]           Parse raw knowledge → JSONL
    govern [--json]              Audit hardened lambdas
    classify [--json] [--suggest]  Classify codebase
    manifold [--work-to-zero]    View manifold
    perceive "prompt" [--file F] [--json]  Perceive prompt geometry
    solve --file F | "prompt"    Full pipeline: perceive → retinue → trace
    self-observe [--repair]      Self-observation + optional repair
    registry [--propose] [--json]  View rules registry
    metrics [--json]             Epidemiological metrics dashboard
    bezdomny                     Bezdomny antibody cycle
"""


def main() -> None:
    root = Path(__file__).resolve().parent.parent.parent
    args = sys.argv[1:]

    if not args or args[0] in ("--help", "-h"):
        print(USAGE)
        return

    command = args[0]
    flags = args[1:]

    # ── Extracted commands (clean architecture) ──

    if command == "crystallize":
        from courage.application.crystallize import run
        run(root, flags)
        return

    if command == "stamp":
        from courage.application.stamp import run
        run(root, flags)
        return

    if command == "normalize":
        from courage.application.normalize import run
        run(root, flags)
        return

    if command == "ingest":
        from courage.application.ingest import run
        run(root, flags)
        return

    if command == "govern":
        from courage.application.govern import run
        run(root, flags)
        return

    # ── Commands that still use OmegaEngine (bridge to Rust) ──

    as_json = "--json" in flags

    if command == "solve":
        from courage.application.solve import run as run_solve
        run_solve(root, flags)
        return

    if command == "bezdomny":
        kernel_dir = root / "anomalon_kernel"
        if not kernel_dir.is_dir():
            kernel_dir = root
        sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
        from lambda_bezdomny import bezdomny_cycle
        bezdomny_cycle(kernel_dir)
        return

    if command == "metrics":
        from anomalon_kernel.courage.engines.metrics_dashboard import cmd_metrics as _cmd_metrics
        kernel_dir = root / "anomalon_kernel"
        if not kernel_dir.is_dir():
            kernel_dir = root
        _cmd_metrics(kernel_dir, flags)
        return

    # Commands requiring OmegaEngine
    from anomalon_kernel.courage.engines._core import OmegaEngine
    engine = OmegaEngine(root)

    if command == "classify":
        _cmd_classify(engine, flags, as_json)

    elif command == "manifold":
        _cmd_manifold(engine, flags)

    elif command == "perceive":
        _cmd_perceive(root, flags, as_json)

    elif command == "self-observe":
        _cmd_self_observe(engine, flags, as_json)

    elif command == "registry":
        _cmd_registry(engine, root, flags, as_json)

    else:
        print(f"Unknown command: {command}")
        print(USAGE)


# ── Bridge commands (thin wrappers around OmegaEngine) ──


def _cmd_classify(engine, flags, as_json):
    suggest = "--suggest" in flags
    if not as_json:
        print(f"Omega Engine — classifying...")
    result = engine.classify()
    if as_json:
        print(json.dumps(result.to_dict(), indent=2))
    else:
        print(f"\n  Verdict: {result.verdict.value.upper()}")
        print(f"  Files scanned: {result.files_scanned}")
        print(f"  Violations: {len(result.violations)}")
        if result.by_rule:
            print("\n  By rule:")
            for rule, count in sorted(result.by_rule.items(), key=lambda x: -x[1]):
                safe_rule = rule.replace("\u03a9", "O")
                print(f"    {safe_rule}: {count}")
        if result.by_severity:
            print("\n  By severity:")
            for sev, count in sorted(result.by_severity.items()):
                print(f"    {sev}: {count}")
        if result.violations:
            print("\n  Top 15 violations:")
            for v in result.violations[:15]:
                rule = v["rule_id"].replace("\u03a9", "O")
                severity = v["severity"]
                file_path = v["file_path"]
                line = v["line"]
                message = v["message"]
                print(f"    [{severity:>7}] {rule}: {file_path}:{line}")
                print(f"             {message[:100]}")
                if suggest and v.get("suggested_fix"):
                    fix_text = v["suggested_fix"]
                    auto = " [auto-fixable]" if v.get("auto_fixable") else ""
                    print(f"             → Fix{auto}: {fix_text[:80]}")


def _cmd_manifold(engine, flags):
    work_to_zero = "--work-to-zero" in flags
    if work_to_zero:
        print("Omega Engine — work-to-zero (full scan + manifold update)...")
        result = engine.work_to_zero()
    else:
        print("Omega Engine — viewing manifold...")
        result = engine.see_manifold()
    print(json.dumps(result, indent=2))


def _cmd_perceive(root, flags, as_json):
    file_flag = None
    prompt_parts = []
    fi = 0
    while fi < len(flags):
        if flags[fi] == "--file" and fi + 1 < len(flags):
            file_flag = flags[fi + 1]
            fi += 2
        elif not flags[fi].startswith("--"):
            prompt_parts.append(flags[fi])
            fi += 1
        else:
            fi += 1

    if file_flag:
        from anomalon_kernel.courage.llm_adapter import extract_prompt_body
        raw = Path(file_flag).read_text(encoding="utf-8")
        prompt = extract_prompt_body(raw)
    elif prompt_parts:
        prompt = " ".join(prompt_parts)
    else:
        prompt = "Manifest the M10 Void into M9 Laws"

    display = f"'{prompt[:80]}...'" if len(prompt) > 80 else f"'{prompt}'"
    print(f"Omega Engine — perceiving: {display}")
    try:
        from courage import prompt_geometry

        geo = prompt_geometry.perceive(prompt)
        out = prompt_geometry.rs_out_prompt(prompt)
        if as_json:
            print(json.dumps({
                "prompt": prompt,
                "system_injection": out,
                "geometry": {
                    "morphism_type": geo.morphism_type,
                    "entropy": geo.entropy,
                    "coherence": geo.coherence,
                    "intent_clarity": geo.intent_clarity,
                    "fingerprint": geo.fingerprint,
                },
            }, indent=2))
        else:
            print(f"\n  Morphism: {geo.morphism_type}")
            print(f"  Entropy:  {geo.entropy:.4f}")
            print(f"  Coherence: {geo.coherence:.4f}")
            print(f"  Intent:   {geo.intent_clarity:.4f}")
            print(f"\n  System Injection:\n{out}")
    except Exception as e:
        print(f"  Error: {e}")


def _cmd_self_observe(engine, flags, as_json):
    repair = "--repair" in flags
    if not as_json:
        mode = "self-observe + repair" if repair else "self-observe (dry run)"
        print(f"Omega Engine — {mode}...")
    result = engine.self_observe_and_repair(auto_forge=repair)

    if as_json:
        print(json.dumps(result, indent=2))
    else:
        obs = result["observation"]
        print(f"\n  Self-verdict: {obs.get('omega_self_verdict', '?')}")
        print(f"  Self-violations: {obs.get('omega_self_violations', 0)}")
        print(f"  Audit ||delta||_1: {obs.get('audit_delta_norm', 0):.2f}")
        print(f"  Bootstrap: {obs.get('bootstrap_status', '?')}")

        mech_count = result.get("mechanical_count", 0)
        forge_count = result.get("forge_count", 0)
        targets = result.get("repair_targets", [])

        if targets:
            print(f"\n  Repair targets ({len(targets)}): {mech_count} mechanical, {forge_count} forge")
            for t in targets[:10]:
                sev = t["worst_severity"]
                kind = t.get("rewrite_kind", "?")
                print(f"    [{sev:>7}] ({kind:>10}) {t['file_path']} ({t['violation_count']} violations)")
                print(f"             {t['violation_summary'][:80]}")
        else:
            print("\n  No repair targets generated.")

        rust = result.get("rust_bridge")
        if rust and not rust.get("error"):
            print(
                f"\n  Rust TowerEndofunctor: {rust.get('applied', 0)} applied, "
                f"{rust.get('rejected', 0)} rejected, "
                f"generation {rust.get('generation', 0)}"
            )
        elif rust and rust.get("error"):
            print(f"\n  Rust bridge error: {rust['error']}")

        if result.get("forge_triggered"):
            forge = result.get("forge_results", [])
            print(f"\n  Forge results ({len(forge)}):")
            for fr in forge:
                print(f"    {fr['file']}: {fr['status']}")


def _cmd_registry(engine, root, flags, as_json):
    propose = "--propose" in flags
    kernel_dir = root / "anomalon_kernel"
    if not kernel_dir.is_dir():
        kernel_dir = root
    registry_path = kernel_dir / "omega_core" / ".rules" / "rules_registry.md"

    if not registry_path.exists():
        print(f"  Error: rules registry not found at {registry_path}")
    elif propose:
        print("Omega Engine -- proposing registry updates...")
        result = engine.classify()
        violations = result.violations if hasattr(result, "violations") else []
        violation_rules: dict[str, int] = {}
        for v in violations:
            rid = v.get("rule_id", "?")
            violation_rules[rid] = violation_rules.get(rid, 0) + 1
        content = registry_path.read_text(encoding="utf-8", errors="replace")
        existing_ids = set(re.findall(r'rule_id:\s*"([^"]+)"', content))
        proposals = []
        for rid, count in sorted(violation_rules.items(), key=lambda x: -x[1]):
            if rid not in existing_ids and rid != "?":
                proposals.append({"rule_id": rid, "violation_count": count,
                                  "proposal": f"Add rule for '{rid}' ({count} violations)"})
        report = {
            "registry_path": str(registry_path),
            "total_violations_analyzed": len(violations),
            "existing_rules": len(existing_ids),
            "proposals": proposals,
        }
        if as_json:
            print(json.dumps(report, indent=2))
        else:
            print(f"\n  Violations analyzed: {report['total_violations_analyzed']}")
            print(f"  Registry path: {report['registry_path']}")
            print(f"  Existing rules: {report['existing_rules']}")
            if proposals:
                print(f"\n  Proposals ({len(proposals)}):")
                for p in proposals[:10]:
                    print(f"    - {p['proposal']}")
            else:
                print("\n  No new rule proposals detected.")
    else:
        print("Omega Engine -- viewing rules registry...")
        content = registry_path.read_text(encoding="utf-8", errors="replace")
        rule_blocks = re.findall(
            r'-\s*rule_id:\s*"([^"]+)"\s*\n\s*title:\s*"([^"]*)"',
            content,
        )
        anomalon_rules = [r for r in rule_blocks if r[0].startswith("ANOMALON")]
        prime_rules = [r for r in rule_blocks if r[0].startswith("PRIME")]
        codex_rules = [r for r in rule_blocks if not r[0].startswith(("ANOMALON", "PRIME"))]
        registry_data = {
            "registry_path": str(registry_path),
            "anomalon_rules": len(anomalon_rules),
            "prime_rules": len(prime_rules),
            "codex_rules": len(codex_rules),
            "total_rules": len(rule_blocks),
            "rules": [{"rule_id": rid, "title": title} for rid, title in rule_blocks],
        }
        if as_json:
            print(json.dumps(registry_data, indent=2))
        else:
            print(f"\n  Registry: {registry_data['registry_path']}")
            print(f"  ANOMALON rules: {registry_data['anomalon_rules']}")
            print(f"  PRIME rules: {registry_data['prime_rules']}")
            print(f"  CODEX rules: {registry_data['codex_rules']}")
            print(f"  Total rules: {registry_data['total_rules']}")
            if registry_data["rules"]:
                print(f"\n  Rules ({len(registry_data['rules'])}):")
                for r in registry_data["rules"]:
                    rid = r["rule_id"]
                    title = r["title"].encode("ascii", "replace").decode("ascii")
                    print(f"    {rid}: {title}")

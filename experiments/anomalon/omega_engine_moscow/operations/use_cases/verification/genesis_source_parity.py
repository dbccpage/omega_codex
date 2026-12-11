"""Check the Rust fixture against original Genesis Python and optionally Lean.

This is a source-replay harness, not a replacement runtime or a general proof
of Rust/Python/Lean equivalence. Historical sources are never rewritten.
"""

from __future__ import annotations

import argparse
import dataclasses
import hashlib
import importlib
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
SOURCE = (
    ROOT
    / "omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_genesis_19l57g1"
)
FIXTURE = Path(__file__).resolve().parents[1] / "tests/data/genesis_source_parity.json"


def plain(value):
    if dataclasses.is_dataclass(value):
        return plain(dataclasses.asdict(value))
    if isinstance(value, dict):
        return {k: plain(v) for k, v in value.items()}
    if isinstance(value, (list, tuple, frozenset)):
        return [plain(v) for v in (sorted(value) if isinstance(value, frozenset) else value)]
    return value


def event(name, args):
    if not args:
        return name
    return {name: plain(args[0] if len(args) == 1 else args)}


def corpus():
    sys.path.insert(0, str(SOURCE / "code"))
    p = importlib.import_module("derivation.primitive_passage")
    r = importlib.import_module("derivation.refusal")
    w = importlib.import_module("derivation.represented")
    c = importlib.import_module("derivation.interpreter_boundary")
    passage_names = {
        "admitOcc": "AdmitOcc",
        "assertWit": "AssertWit",
        "admitWit": "AdmitWit",
        "protect": "Protect",
        "declareObs": "DeclareObs",
        "refineCol": "RefineCol",
        "addCol": "AddCol",
        "refuse": "Refuse",
        "setBudget": "SetBudget",
        "setLicense": "SetLicense",
        "halt": "Halt",
    }
    events = [
        ("admitOcc", 10),
        ("admitOcc", 99),
        ("assertWit", 0, 1),
        ("assertWit", 0, 0),
        ("assertWit", 0, 9),
        ("admitWit", 0, 1),
        ("protect", 0, 1),
        ("declareObs",),
        ("refineCol", (), 0),
        ("refineCol", (0,), 1),
        ("refineCol", (0,), 2),
        ("addCol", (0,)),
        ("addCol", (9,)),
        ("addCol", ()),
        ("refuse", 0, 1),
        ("refuse", 0, 9),
        ("setBudget", 0),
        ("setBudget", 2),
        ("setLicense", False),
        ("halt",),
    ]
    base = p.PS(
        occ=(10, 20, 30), asserted=((0, 1), (1, 2)), wit=((0, 1), (1, 2)), prot=((0, 1), (1, 2))
    )
    states = [p.GENESIS_P, base]
    for obs in [(), ((),), ((0,),)]:
        for budget, licensed in [(0, True), (1, False), (2, True)]:
            states.append(dataclasses.replace(base, obs=obs, budget=budget, licensed=licensed))
    states += [
        dataclasses.replace(base, halted=True),
        dataclasses.replace(base, obs=(), refusals=((0, 1),)),
        p.PS(wit=((0, 9),), prot=((0, 9),), obs=()),
        p.graph_at(3),
    ]
    passage = [
        {
            "before": plain(s),
            "event": event(passage_names[e[0]], e[1:]),
            "after": plain(p.pstep(s, e)),
        }
        for s in states
        for e in events
    ]
    proposals = [
        {
            "state": plain(s),
            "blocks": [
                [event(passage_names[e[0]], e[1:]) for e in block] for block in p.next_family_p(s)
            ],
        }
        for s in states
    ]
    world_names = {
        "admit": "Admit",
        "require": "Require",
        "mark": "Mark",
        "addView": "AddView",
        "refuse": "Refuse",
        "note": "Note",
        "setBudget": "SetBudget",
        "setAugLicense": "SetAugLicense",
    }
    world = [
        {
            "description": plain(d),
            "before": plain(s),
            "event": event(world_names[e[0]], e[1:]),
            "after": plain(c.interp_step(d, s, e)),
        }
        for d in c.all_descs()
        for _, s, e in c.BASIS
    ]
    for s in [w.GENESIS, w.replay(w.PIGEON_HISTORY)]:
        for e in [
            ("admit", 7),
            ("require", 0, 1),
            ("require", 0, 0),
            ("mark", (0,), 1),
            ("addView", (1,)),
            ("refuse", 1, 2),
            ("note", 2),
            ("setBudget", 0),
            ("setAugLicense", False),
        ]:
            result = c.interp_step(c.KERNEL_DESC, s, e)
            if result != w.step(s, e):
                raise ValueError("Original Python sealed-kernel parity failed")
            world.append(
                {
                    "description": plain(c.KERNEL_DESC),
                    "before": plain(s),
                    "event": event(world_names[e[0]], e[1:]),
                    "after": plain(result),
                }
            )
    refusal = []
    modes = {
        "Silent": "silent",
        "Meta": "meta",
        "Fact": "fact",
        "ReifyUntagged": "reify_untagged",
        "ReifyTagged": "reify_tagged",
        "Occurrence": "silent",
    }
    history = [
        r.Sup("7"),
        r.Inst(0),
        r.Adm("7"),
        r.Adm("7"),
        r.Form(),
        r.Inst(1),
        r.Inst(9),
        r.Adm("9"),
        r.Inst(0),
    ]
    for mode, name in modes.items():
        state = r.EMPTY
        for e in history:
            after = r.step(state, e, r.DISCIPLINES[name], mode == "Occurrence")
            rust_name = {"Sup": "Supply", "Adm": "Admit", "Form": "Form", "Inst": "Instance"}[
                type(e).__name__
            ]
            refusal.append(
                {
                    "mode": mode,
                    "before": plain(state),
                    "event": event(rust_name, tuple(dataclasses.asdict(e).values())),
                    "after": plain(after),
                }
            )
            state = after
    files = [
        "code/derivation/primitive_passage.py",
        "code/derivation/refusal.py",
        "code/derivation/represented.py",
        "code/derivation/interpreter_boundary.py",
        "lean4/Derivation/PrimitivePassage.lean",
        "lean4/Derivation/Refusal.lean",
        "lean4/Derivation/Constitution.lean",
        "lean4/Derivation/Represented.lean",
    ]
    return {
        "source_sha256": {f: hashlib.sha256((SOURCE / f).read_bytes()).hexdigest() for f in files},
        "passage": passage,
        "constitution": world,
        "refusal": refusal,
        "proposals": proposals,
    }


def lean_value(value):
    if isinstance(value, bool):
        return str(value).lower()
    if isinstance(value, int):
        return str(value)
    if value is None:
        return "none"
    if isinstance(value, list):
        return "[" + ", ".join(lean_value(v) for v in value) + "]"
    raise ValueError(f"Unsupported Lean literal: {type(value)}")


def lean_state(state, kind):
    renames = {"aug_licensed": "augLicensed"}
    pairs = {"asserted", "wit", "prot", "reqs", "refusals"}
    fields = []
    for key, value in state.items():
        if key in pairs:
            text = "[" + ", ".join(f"({i}, {j})" for i, j in value) + "]"
        elif key == "obs":
            text = "none" if value is None else "some " + lean_value(value)
        else:
            text = lean_value(value)
        fields.append(f"{renames.get(key, key)} := {text}")
    return "({ " + ", ".join(fields) + " } : " + kind + ")"


def lean_event(e, world=False):
    name, value = (e, None) if isinstance(e, str) else next(iter(e.items()))
    name_map = {
        "Admit": "admitTok",
        "Require": "require",
        "Mark": "mark",
        "AddView": "addView",
        "Refuse": "refuse",
        "Note": "note",
        "SetBudget": "setBudget",
        "SetAugLicense": "setAugLicense",
    }
    args = (
        []
        if value is None
        else value
        if name in {"AssertWit", "AdmitWit", "Protect", "RefineCol", "Refuse", "Require", "Mark"}
        else [value]
    )
    lean_name = name_map[name] if world else name[0].lower() + name[1:]
    return "(." + lean_name + (" " if args else "") + " ".join(lean_value(a) for a in args) + ")"


def _derivation_imports(text: str) -> list[str]:
    found = []
    for line in text.splitlines():
        if not line.startswith("import "):
            continue
        found.extend(
            dependency
            for dependency in line.split()[1:]
            if dependency.startswith("Derivation.")
        )
    return found


def _compile_lean_module(module, source_root, lean, build, env, done):
    if module in done:
        return
    path = source_root / (module.replace(".", "/") + ".lean")
    for dependency in _derivation_imports(path.read_text()):
        _compile_lean_module(dependency, source_root, lean, build, env, done)
    output = build / (module.replace(".", "/") + ".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        [lean, "-o", str(output), str(path)], cwd=source_root, env=env, check=True, timeout=60
    )
    done.add(module)


def _reduced_refusal_state(state):
    return (
        "(⟨"
        + lean_value([int(token) for token in state["data"]])
        + ", "
        + lean_value(state["tags"])
        + ", "
        + str(state["refusals"])
        + "⟩ : Refusal.RState)"
    )


def _passage_lines(cases) -> list[str]:
    return [
        "example : PrimitivePassage.step "
        + lean_state(case["before"], "PrimitivePassage.PState")
        + " "
        + lean_event(case["event"])
        + " = "
        + lean_state(case["after"], "PrimitivePassage.PState")
        + " := by decide"
        for case in cases
    ]


def _constitution_lines(cases) -> list[str]:
    lines = []
    for case in cases:
        desc = (
            "(⟨"
            + ", ".join(lean_value(value) for value in case["description"].values())
            + "⟩ : Constitution.ConstitutionDesc)"
        )
        lines.append(
            "example : Constitution.interpStep "
            + desc
            + " "
            + lean_state(case["before"], "Represented.World")
            + " "
            + lean_event(case["event"], True)
            + " = "
            + lean_state(case["after"], "Represented.World")
            + " := by decide"
        )
    return lines


def _proposal_lines(cases) -> list[str]:
    lines = []
    for case in cases:
        blocks = (
            "["
            + ", ".join(
                "[" + ", ".join(lean_event(event) for event in block) + "]"
                for block in case["blocks"]
            )
            + "]"
        )
        lines.append(
            "example : PrimitivePassage.nextFamilyP "
            + lean_state(case["state"], "PrimitivePassage.PState")
            + " = "
            + blocks
            + " := by decide"
        )
    return lines


def _refusal_lines(cases) -> list[str]:
    # Original Lean uses the reduced admission signature. Check the precise
    # projection, not a claim that its state has Python's forms/instances.
    lines = []
    modes = {
        "Silent": "silent",
        "Meta": "metaMarker",
        "Fact": "fact",
        "ReifyUntagged": "reifyUntagged",
        "ReifyTagged": "reifyTagged",
    }
    for case in cases:
        event = case["event"]
        name, value = (event, None) if isinstance(event, str) else next(iter(event.items()))
        translated = "(.admitTok " + str(int(value)) + ")" if name == "Admit" else "(.supply 7)"
        mode = modes.get(case["mode"])
        function = "Refusal.stepOcc" if mode is None else "Refusal.stepR ." + mode
        lines.append(
            "example : "
            + function
            + " "
            + _reduced_refusal_state(case["before"])
            + " "
            + translated
            + " = "
            + _reduced_refusal_state(case["after"])
            + " := by decide"
        )
    return lines


def check_lean(data, lean, build):
    build.mkdir(parents=True, exist_ok=True)
    source_root = SOURCE / "lean4"
    env = dict(os.environ, LEAN_PATH=str(build))
    done = set()
    modules = ["Derivation.PrimitivePassage", "Derivation.Constitution", "Derivation.Refusal"]
    for module in modules:
        _compile_lean_module(module, source_root, lean, build, env, done)
    lines = [
        *("import " + module for module in modules),
        "set_option maxRecDepth 4096",
        "set_option maxHeartbeats 4000000",
        *_passage_lines(data["passage"]),
        *_constitution_lines(data["constitution"]),
        *_proposal_lines(data["proposals"]),
        *_refusal_lines(data["refusal"]),
    ]
    generated = build / "SourceParity.lean"
    generated.write_text("\n".join(lines) + "\n")
    subprocess.run([lean, str(generated)], cwd=build, env=env, check=True, timeout=60)
    print(
        json.dumps(
            {
                "lean_modules_compiled": len(done),
                "lean_case_assertions": sum(
                    len(data[key]) for key in ("passage", "constitution", "refusal", "proposals")
                ),
            }
        )
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", action="store_true", help="Explicitly regenerate the checked-in fixture"
    )
    parser.add_argument(
        "--lean", help="Lean executable for original-source compilation and case replay"
    )
    parser.add_argument("--lean-build-dir", type=Path)
    args = parser.parse_args()
    data = corpus()
    if args.write:
        FIXTURE.parent.mkdir(parents=True, exist_ok=True)
        FIXTURE.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    if data != json.loads(FIXTURE.read_text()):
        raise ValueError("Source corpus changed; inspect before regenerating fixture")
    print(
        json.dumps(
            {
                "python_cases": {
                    k: len(data[k]) for k in ("passage", "constitution", "refusal", "proposals")
                },
                "fixture_sha256": hashlib.sha256(FIXTURE.read_bytes()).hexdigest(),
            }
        ),
        flush=True,
    )
    if args.lean:
        if args.lean_build_dir is None:
            parser.error("--lean-build-dir is required with --lean")
        check_lean(data, args.lean, args.lean_build_dir.resolve())


if __name__ == "__main__":
    main()

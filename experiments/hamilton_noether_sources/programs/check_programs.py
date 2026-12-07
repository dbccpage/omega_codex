"""Read the shipped Hamilton–Noether program texts and report the folder criteria.

The program bodies are whatever is on disk next to this file. This script does
not contain those bodies, and it does not accept an alternate directory.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path


BOUND = (
    "does not derive Born probabilities, Everett's interpretation, "
    "Bell correlations, or physical laws from marks alone"
)

REQUIRED_PROGRAMS = (
    "continuum",
    "hamilton-jacobi",
    "everettian-qm",
    "double-slit",
    "dynamics",
)
EXTRA_LINES = (
    "l1-hilbert",
    "finite-qm-wdp",
)
KNOWN = REQUIRED_PROGRAMS + EXTRA_LINES

LINK = re.compile(r"\[[^\]]*\]\(([^)]+)\)")


def repo_root(start: Path) -> Path:
    for candidate in (start, *start.parents):
        marker = (
            candidate
            / "experiments"
            / "hamilton_noether_sources"
            / "programs"
            / "check_programs.py"
        )
        if marker.is_file():
            return candidate
    raise SystemExit("FAIL: repository root not found from the check script")


def read_text(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def header(text: str) -> tuple[str | None, str | None]:
    program_id = None
    role = None
    for line in text.splitlines()[:40]:
        if line.startswith("program_id:"):
            program_id = line.split(":", 1)[1].strip()
        elif line.startswith("role:"):
            role = line.split(":", 1)[1].strip()
    return program_id, role


def section(text: str, title: str) -> str | None:
    match = re.search(rf"^## {re.escape(title)}\s*$", text, re.M)
    if match is None:
        return None
    rest = text[match.end() :]
    nxt = re.search(r"^## ", rest, re.M)
    return rest[: nxt.start()] if nxt else rest


def compact(text: str) -> str:
    return re.sub(r"\s+", "", text)


def numbered_steps(body: str) -> int:
    return len(re.findall(r"^\d+\. ", body, re.M))


def sentences(text: str) -> list[str]:
    return re.split(r"(?<=[.!?])\s+", text)


def claims_continuous_is_lean_checked(text: str) -> bool:
    for sentence in sentences(text):
        lowered = sentence.lower()
        if "continuous" not in lowered or "lean" not in lowered:
            continue
        if not re.search(r"prove|proved|check", lowered):
            continue
        if re.search(r"\b(not|never)\b", lowered):
            continue
        return True
    return False


def resolve_links(path: Path, text: str, root: Path) -> list[tuple[str, str, str, str]]:
    rows: list[tuple[str, str, str, str]] = []
    rel_source = path.relative_to(root).as_posix()
    for match in LINK.finditer(text):
        raw = match.group(1).strip()
        target_part = raw.split("#", 1)[0].strip()
        if not target_part:
            continue
        if re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*://", target_part) or target_part.startswith("mailto:"):
            rows.append(("external", rel_source, raw, ""))
            continue
        if re.match(r"^[A-Za-z]:[\\/]", target_part):
            rows.append(("broken", rel_source, raw, "absolute path"))
            continue
        resolved = (path.parent / target_part).resolve()
        try:
            rel_target = resolved.relative_to(root).as_posix()
        except ValueError:
            rows.append(("broken", rel_source, raw, "outside repository"))
            continue
        if not resolved.is_file():
            rows.append(("broken", rel_source, raw, rel_target))
            continue
        rows.append(("ok", rel_source, raw, rel_target))
    return rows


def fail(messages: list[str], detail: str) -> None:
    messages.append(detail)


def check_common(text: str, messages: list[str], label: str) -> None:
    for title in ("Start", "Steps", "Terms", "Checked and paper", "Bound"):
        body = section(text, title)
        if body is None:
            fail(messages, f"{label}: missing section {title}")
            continue
        if title == "Steps" and numbered_steps(body) < 3:
            fail(messages, f"{label}: fewer than three numbered steps")
        if title == "Start" and ("D:" not in body or "Z:" not in body):
            fail(messages, f"{label}: Start does not name the maps D and Z")
    bound_body = section(text, "Bound") or ""
    if BOUND not in bound_body:
        fail(messages, f"{label}: Bound section lacks the package non-derivation sentence")


def check_continuum(text: str, messages: list[str]) -> None:
    lowered = text.lower()
    if "2^n" not in lowered or "inverse-of-three" not in lowered:
        fail(messages, "continuum: dyadic orders or inverse-of-three counterthread is absent")
    if "nested" not in lowered or "r^{-1}(\\{t\\})" not in compact(text):
        fail(messages, "continuum: nested reading fibres identity is absent")
    if "pontryagin" not in lowered or "discrete" not in lowered or "circle" not in lowered:
        fail(messages, "continuum: Pontryagin discrete-versus-circle topology choice is absent")
    if "pc-1" not in lowered or "1/(6n^2)" not in compact(lowered):
        fail(messages, "continuum: PC-1 or sharp square-readout budget is absent")
    if "circle_haar.lean" not in text or "owe-48" not in lowered:
        fail(messages, "continuum: circle_haar.lean or OWE-48 boundary is absent")
    if "meron_source_response.py" not in text or "meron_wilsonian_bridge.py" not in text:
        fail(messages, "continuum: meron bridge scripts are absent")
    if "owe-10" not in lowered or "remains open" not in lowered:
        fail(messages, "continuum: OWE-10 open realization status is absent")
    if claims_continuous_is_lean_checked(text):
        fail(messages, "continuum: continuous results are reported as Lean-checked")
    if section(text, "Counterexamples") is None:
        fail(messages, "continuum: missing Counterexamples section")


def check_hamilton_jacobi(text: str, messages: list[str]) -> None:
    folded = compact(text)
    if "S_{k+1}(y)=\\min" not in folded:
        fail(messages, "hamilton-jacobi: finite least-cost append recurrence is absent")
    if "\\partial_tS+H(t,x,\\nabla_xS)=0" not in folded:
        fail(messages, "hamilton-jacobi: continuous endpoint equation is absent")
    if "continuous endpoint equation is a paper derivation" not in text:
        fail(messages, "hamilton-jacobi: continuous form is not labeled a paper derivation")
    if "finite least-cost edge-append recurrence is the part the note says Lean checks" not in text:
        fail(messages, "hamilton-jacobi: finite append is not labeled as the note's Lean check")
    if claims_continuous_is_lean_checked(text):
        fail(messages, "hamilton-jacobi: continuous form is reported as Lean-checked")
    if "drops an extension test" not in text or "costs 0 and 1" not in text:
        fail(messages, "hamilton-jacobi: extension-test counterexample is absent")
    if "only the second permits" not in text:
        fail(messages, "hamilton-jacobi: extension-test block is absent")
    if "pointwise minimum fails to be differentiable" not in text:
        fail(messages, "hamilton-jacobi: non-differentiable pointwise minimum is absent")
    if section(text, "Counterexamples") is None:
        fail(messages, "hamilton-jacobi: missing Counterexamples section")


def check_everett(text: str, messages: list[str]) -> None:
    if "relative state" not in text.lower() and "relative states" not in text.lower():
        fail(messages, "everettian-qm: relative states are absent")
    if "not needed and not excluded" not in text:
        fail(messages, "everettian-qm: worlds verdict is absent")
    if "two-route" not in text and "two routes" not in text.lower():
        fail(messages, "everettian-qm: two-route records are absent")
    if "you can decline the reading and you cannot refute it" not in text:
        fail(messages, "everettian-qm: folder refusal to refute the reading is absent")
    if re.search(r"marks alone (do |can )?derive Everett", text):
        fail(messages, "everettian-qm: text derives Everett's interpretation from marks")


def check_double_slit(text: str, messages: list[str]) -> None:
    if "add first and are squared afterward" not in text:
        fail(messages, "double-slit: add-then-square interference is absent")
    if "|a + b|^2" not in text:
        fail(messages, "double-slit: summed-amplitude square is absent")
    if "multiplied by the overlap" not in text or "d_L|d_R" not in text:
        fail(messages, "double-slit: overlap suppression is absent")
    required = "does not establish consciousness, simulation, or many worlds"
    body = section(text, "What this experiment does not establish") or ""
    if required not in body.lower():
        fail(messages, "double-slit: three non-establishments are absent")
    for name in ("Consciousness.", "Simulation.", "Many worlds."):
        if name not in body:
            fail(messages, f"double-slit: missing non-establishment {name}")


def check_dynamics(text: str, messages: list[str]) -> None:
    if "virtual work" not in text.lower():
        fail(messages, "dynamics: virtual work is absent")
    if "incoming discrete momentum equals the outgoing discrete momentum" not in text:
        fail(messages, "dynamics: discrete momentum balance is absent")
    folded = compact(text)
    if "\\dotp=L_q" not in folded:
        fail(messages, "dynamics: Euler–Lagrange equation is absent")
    if "\\dotq=H_p" not in folded or "\\dotp=-H_q" not in folded:
        fail(messages, "dynamics: Hamilton equations are absent")
    if "p^{2}/2" not in text or "(q + tp, p)" not in text:
        fail(messages, "dynamics: picture-sheet Hamiltonian motion is absent")
    if "Noether" not in text or "its charge is p" not in text:
        fail(messages, "dynamics: Noether example is absent")
    refusal = section(text, "Refusals") or ""
    if (
        "refuses the identification of these equations of motion with the Hamilton–Jacobi action equation"
        not in refusal
    ):
        fail(messages, "dynamics: Hamilton–Jacobi refusal is absent")
    if (
        "a product-rule generator on matrices is not the classical area-preserving hamiltonian flow"
        not in refusal.lower()
    ):
        fail(messages, "dynamics: algebraic-generator refusal is absent")


def check_l1(text: str, role: str, messages: list[str]) -> None:
    if role == "deferral":
        check_deferral(text, "l1-hilbert", messages)
        return
    if "quarter-turn" not in text.lower():
        fail(messages, "l1-hilbert: quarter-turn is absent")
    if "holonomy" not in text.lower():
        fail(messages, "l1-hilbert: holonomy sentence is absent")
    if "signed" not in text.lower():
        fail(messages, "l1-hilbert: signed mixing is absent")
    if "does not derive a unique Hilbert geometry" not in text:
        fail(messages, "l1-hilbert: Hilbert-geometry limit is absent")


def check_finite(text: str, role: str, messages: list[str]) -> None:
    if role == "deferral":
        check_deferral(text, "finite-qm-wdp", messages)
        return
    if "product rule" not in text.lower():
        fail(messages, "finite-qm-wdp: product-rule generator is absent")
    if "inputs or obstructions" not in text.lower():
        fail(messages, "finite-qm-wdp: inputs-or-obstructions status is absent")
    for needle in ("Born", "Bell", "14/5", "records"):
        if needle not in text:
            fail(messages, f"finite-qm-wdp: {needle} boundary is absent")


def check_deferral(text: str, program_id: str, messages: list[str]) -> None:
    reason = ""
    for line in text.splitlines():
        if line.startswith("why_not_split:"):
            reason = line.split(":", 1)[1].strip()
    if len(reason) < 40:
        fail(messages, f"{program_id}: deferral does not say why it is not split out")
    if program_id not in text:
        fail(messages, f"{program_id}: deferral does not name the line")


def load_programs(directory: Path) -> tuple[dict[str, tuple[Path, str, str]], list[str]]:
    messages: list[str] = []
    found: dict[str, tuple[Path, str, str]] = {}
    paths = sorted(directory.glob("*.md"))
    if not paths:
        fail(messages, "no program texts found beside the check")
        return found, messages
    for path in paths:
        text = read_text(path)
        program_id, role = header(text)
        if program_id is None or role not in ("program", "deferral"):
            fail(messages, f"{path.name}: missing program_id or role")
            continue
        if program_id not in KNOWN:
            fail(messages, f"unaccounted line {program_id}")
            continue
        if program_id in found:
            fail(messages, f"duplicate program_id {program_id}")
            continue
        found[program_id] = (path, role, text)
    for program_id in KNOWN:
        if program_id not in found:
            fail(messages, f"missing line {program_id}")
    return found, messages


def real_read_lines(found: dict[str, tuple[Path, str, str]], root: Path) -> list[str]:
    lines = []
    for program_id in sorted(found):
        path, _role, _text = found[program_id]
        lines.append("READ: " + path.relative_to(root).as_posix())
    return lines


def main(argv: list[str]) -> int:
    here = Path(__file__).resolve().parent
    root = repo_root(here)
    found, messages = load_programs(here)
    link_rows: list[tuple[str, str, str, str]] = []
    readme = root / "experiments" / "hamilton_noether_sources" / "archive" / "README.md"
    if not readme.is_file() or BOUND not in read_text(readme):
        fail(messages, "folder README does not state the package bound")
    for program_id, (path, role, text) in sorted(found.items()):
        if role == "program":
            check_common(text, messages, program_id)
        else:
            bound_body = section(text, "Bound") or ""
            if BOUND not in bound_body:
                fail(messages, f"{program_id}: deferral lacks the package bound")
            check_deferral(text, program_id, messages)
        link_rows.extend(resolve_links(path, text, root))
        if program_id in REQUIRED_PROGRAMS and role != "program":
            fail(messages, f"{program_id} is not a program")
        if program_id == "continuum" and role == "program":
            check_continuum(text, messages)
        elif program_id == "hamilton-jacobi" and role == "program":
            check_hamilton_jacobi(text, messages)
        elif program_id == "everettian-qm" and role == "program":
            check_everett(text, messages)
        elif program_id == "double-slit" and role == "program":
            check_double_slit(text, messages)
        elif program_id == "dynamics" and role == "program":
            check_dynamics(text, messages)
        elif program_id == "l1-hilbert":
            check_l1(text, role, messages)
        elif program_id == "finite-qm-wdp":
            check_finite(text, role, messages)
    present = [program_id for program_id in REQUIRED_PROGRAMS if program_id in found]
    if len({found[program_id][0] for program_id in present}) != len(present):
        fail(messages, "named lines are not separate files")
    broken = [row for row in link_rows if row[0] == "broken"]
    if broken:
        for row in broken:
            fail(messages, f"broken link {row[1]} -> {row[2]} ({row[3]})")
    if "--links" in argv:
        for row in sorted(link_rows):
            print(f"{row[0]}\t{row[1]}\t{row[2]}\t{row[3]}")
        print(f"BROKEN: {len(broken)}")
        return 1 if broken or messages else 0
    roles = {program_id: found[program_id][1] for program_id in sorted(found)}
    found_ids = sorted(found)
    passed = not messages
    external = sum(1 for row in link_rows if row[0] == "external")
    ok = sum(1 for row in link_rows if row[0] == "ok")
    lines = [
        "PROGRAM_SET: " + " ".join(found_ids),
        "ROLES: " + " ".join(f"{program_id}={roles[program_id]}" for program_id in found_ids),
        "BOUND_VERDICT: " + ("pass" if passed else "fail"),
        "CONTINUUM: "
        + (
            "pass dyadic-and-inverse-of-three=present nested-fibres=present "
            "pontryagin-topologies=present pc1-and-square-budget=present "
            "circle-haar-and-owe48=present meron-bridges=present owe10-open=present"
            if passed
            else "fail"
        ),
        "HAMILTON_JACOBI: "
        + (
            "pass finite-append=present continuous-endpoint=present "
            "paper-versus-finite=continuous-paper,finite-lean-check "
            "counterexamples=extension-test,nondifferentiable-minimum"
            if passed
            else "fail"
        ),
        "EVERETTIAN_QM: "
        + (
            "pass relative-states=present worlds=not-needed-and-not-excluded two-route-records=present"
            if passed
            else "fail"
        ),
        "DOUBLE_SLIT: "
        + (
            "pass add-then-square=present overlap-suppression=present "
            "non-establishments=consciousness,simulation,many-worlds"
            if passed
            else "fail"
        ),
        "DYNAMICS: "
        + (
            "pass virtual-work=present discrete-and-continuous-motion=present "
            "hamiltonian-motion=present noether=present "
            "refuses-hamilton-jacobi=present refuses-algebraic-generator=present"
            if passed
            else "fail"
        ),
        "EXTRA_LINES: "
        + " ".join(f"{program_id}={roles[program_id]}" for program_id in found_ids if program_id in EXTRA_LINES),
        f"CITED_PATHS: {'pass' if passed else 'fail'} in-repo={ok} external={external} broken={len(broken)}",
    ]
    lines.extend(real_read_lines(found, root))
    if messages:
        lines.extend(f"FAIL: {item}" for item in messages)
    lines.append("VERDICT: " + ("pass" if passed else "fail"))
    sys.stdout.write("\n".join(lines) + "\n")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

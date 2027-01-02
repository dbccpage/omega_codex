"""Pure SVG rendering domain service for the 36 x 24 inch Atlas wall posters."""

from __future__ import annotations

import csv
import io
import json
import math
from typing import Any
from xml.etree import ElementTree as ET

from ..rop import AtlasErrorCode, Err, Ok, Refusal, Result
from .edition_rules import read_edition_payload

SVG_NS = "http://www.w3.org/2000/svg"
XLINK_NS = "http://www.w3.org/1999/xlink"
ET.register_namespace("", SVG_NS)
ET.register_namespace("xlink", XLINK_NS)

PAPER = "#fbf8ef"
INK = "#173a37"
MUTED = "#465e56"
GREEN = "#26745d"
GOLD = "#94651c"
RUST = "#a54427"
OTHER = "#84928c"
RULE = "#b7c6b9"
SANS = "DM Sans, Liberation Sans, sans-serif"
SERIF = "Baskervville, Noto Serif, serif"
MONO = "IBM Plex Mono, DejaVu Sans Mono, monospace"

RUNGS = [
    ("OWE-203", "To read U0 as a bit, choose an end and decide equality."),
    ("DER-183", "The partner flips a bit. NAND supplies conjunction."),
    ("DER-500", "An injective step, fresh origin and induction recover counting."),
    ("DER-16111", "Finite block counts extend to rates on real-analysis terms."),
    ("DER-600", "Decide sameness with finite contexts and decidable readings."),
    ("DER-14302", "Witnessed paths retain the symmetries of a presentation."),
    ("DER-14901", "A rewrite system checks reach. Self-hosting stays open."),
]
EXIT = {
    "MET_WITH_BORROWED_TWO": ("BORROWED TWO", GOLD),
    "MET_WITH_PRICED_EXCLUDED_MIDDLE": ("LOGIC PRICED", GOLD),
    "PARTLY_MET": ("PARTLY MET", RUST),
    "MET_FOR_FINITE": ("FINITE CLASS", GREEN),
    "NOT_MET": ("EXIT OPEN", RUST),
}
HOST_INPUTS = {
    "OWE-01": ("The formal host", "Lean core supplies the language and its rules."),
    "DER-800": ("Order an unordered pair", "Choosing an order uniformly costs BinarySelection."),
    "DER-402": ("Read off an ordered edge", "Uniform extraction of the pointing costs UniqueChoice."),
    "DER-400": ("Locate a difference", "Each cell costs excluded middle plus unique choice into Bool."),
    "DER-14102": ("Choose across U0 families", "A section for every orbit family costs BinarySelection."),
    "DER-16120": ("Restrict to finite inputs", "On Fin n, every total relation has a section in Prop."),
}
EDGE_STYLE = {
    "supplies_terms": ("Supplies terms", GOLD, "3 5"),
    "motivates_bridge": ("Motivates the question", RUST, "9 5"),
    "extends_to": ("Partial result", GREEN, ""),
}
FORK_TASK = "../dag/derivations/01_pregenesis/owe_200/fork_quotient_task.md"


def _element(parent: ET.Element, name: str, **attrs: Any) -> ET.Element:
    return ET.SubElement(
        parent,
        f"{{{SVG_NS}}}{name}",
        {k.replace("_", "-"): str(v) for k, v in attrs.items()},
    )


def _text(parent: ET.Element, x: Any, y: Any, value: str, size: Any, color: str = INK, family: str = SANS, **attrs: Any) -> None:
    _element(parent, "text", x=x, y=y, fill=color, font_size=size, font_family=family, **attrs).text = value


def _rect(parent: ET.Element, x: Any, y: Any, width: Any, height: Any, fill: str, **attrs: Any) -> ET.Element:
    return _element(parent, "rect", x=x, y=y, width=width, height=height, fill=fill, **attrs)


def _path(parent: ET.Element, shape: str, color: str, width: Any = 1, **attrs: Any) -> ET.Element:
    return _element(parent, "path", d=shape, fill="none", stroke=color, stroke_width=width, **attrs)


def _link(parent: ET.Element, href: str, title: str) -> ET.Element:
    anchor = _element(parent, "a", href=href)
    anchor.set(f"{{{XLINK_NS}}}href", href)
    _element(anchor, "title").text = title
    return anchor


def _record(parent: ET.Element, node: dict[str, Any]) -> ET.Element:
    return _link(parent, "reconstruction_map.html#" + node["id"], node["id"] + " · " + node["title"])


def _record_color(status: str) -> str:
    if status == "OPEN_PROOF_OBLIGATION":
        return RUST
    if status in {"SUPPLIED_HOST_TERMS", "PRICED_PROOF_OBLIGATION", "UNFREEZING_CHOICE", "DERIVED_CONDITIONALLY"}:
        return GOLD
    if status == "DISCHARGED_PROOF_OBLIGATION" or "VERIFIED" in status:
        return GREEN
    return OTHER


def _source_color(status: str) -> str:
    if status == "OPEN":
        return RUST
    if status in {"PROVED_LEAN", "COMPUTATIONALLY_CHECKED"}:
        return GREEN
    if status in {"CONDITIONAL", "IMPORTED_ASSUMPTION", "ADMITTED_PRIMITIVE"}:
        return GOLD
    return OTHER


def validate_wall_sources(html: str, steps_tsv: str) -> Result[tuple[dict[str, Any], list[dict[str, str]]], Refusal]:
    edition_res = read_edition_payload(html)
    if edition_res.is_err:
        return Err(edition_res.unwrap_err())
    data = edition_res.unwrap()
    steps = list(csv.DictReader(io.StringIO(steps_tsv), delimiter="\t"))
    seen: set[str] = set()
    for row in steps:
        key = row["dag_id"]
        if key in seen or data["spine"]["assignments"].get(key) != row["rung"]:
            return Err(Refusal(AtlasErrorCode.STALE_CROSSWALK, f"Stale pictured route at {key}"))
        seen.add(key)
        if (
            row["dag_revision"] != data["dag_revision"]
            or row["claim_map_revision"] != data["revision"]
            or row["dag_status"] != data["nodes"][key]["status_detail"]
        ):
            return Err(Refusal(AtlasErrorCode.STALE_CROSSWALK, f"Stale status at {key}"))
    if seen != {k for k, v in data["spine"]["assignments"].items() if v.startswith("R")}:
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "Missing records from the seven-rung route"))
    return Ok((data, steps))


def _new_poster(title: str, description: str) -> ET.Element:
    svg = ET.Element(
        f"{{{SVG_NS}}}svg",
        {"width": "36in", "height": "24in", "viewBox": "0 0 1800 1200", "role": "img", "aria-labelledby": "wall-title wall-desc"},
    )
    _element(svg, "title", id="wall-title").text = title
    _element(svg, "desc", id="wall-desc").text = description
    _element(svg, "style").text = "@media screen { svg:root { width:100vw; height:100vh } }"
    _rect(svg, 0, 0, 1800, 1200, PAPER)
    return svg


def build_overview_svg(data: dict[str, Any], steps: list[dict[str, str]]) -> Result[ET.Element, Refusal]:
    svg = _new_poster(
        "Genesis to Cosmos · Omega Codex wall map",
        "Seven rungs, six inputs to the open Lean host question, and the complete linked register with open counts.",
    )
    _rect(svg, 0, 0, 1800, 161, INK)
    _text(svg, 59, 40, "OMEGA CODEX   /   RECONSTRUCTION ATLAS", 16, "#a7cbbc", MONO, letter_spacing="1.7", font_weight="bold")
    _text(svg, 54, 112, "Genesis to Cosmos", 72, "#fff9e8", SERIF)
    _text(svg, 60, 143, "From the U0 orbit toward a self-hosted checker", 21, "#d9e6d9")
    for x, value, label in [
        (1030, sum(n["status_detail"] == "OPEN_PROOF_OBLIGATION" for n in data["nodes"].values()), "Native open"),
        (1283, len(data["nodes"]), "Native nodes"),
        (1537, len(data["edges"]), "Native edges"),
    ]:
        _text(svg, x, 91, f"{value:,}", 49, "#fff9e8", SERIF)
        _text(svg, x + 2, 125, label, 19, "#b9d6ca")
    _path(svg, "M648 188 V762", RULE)

    # Spine
    _text(svg, 58, 213, "The seven rungs", 37, family=SERIF)
    _text(svg, 59, 242, "Reading order from the supplied floor to the engine", 18, MUTED)
    _path(svg, "M76 289 V726", RULE, 2)
    rungs = data["spine"]["rungs"]
    if len(rungs) != len(RUNGS):
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "Review the wall captions for the current spine"))
    for i, (rung, (key, caption)) in enumerate(zip(rungs, RUNGS)):
        if data["spine"]["assignments"].get(key) != rung["key"]:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"{key} has moved from {rung['key']}"))
        y = 289 + i * 73
        label, color = EXIT[rung["status"]]
        node = _record(svg, data["nodes"][key])
        _element(node, "circle", cx=76, cy=y, r=18, fill=PAPER, stroke=INK, stroke_width=1.4)
        _text(node, 76, y + 5, rung["key"], 14, family=MONO, text_anchor="middle", font_weight="bold")
        _text(node, 107, y + 2, rung["name"], 25, family=SERIF)
        _text(node, 619, y + 1, label, 13, color, MONO, text_anchor="end", font_weight="bold")
        _text(node, 108, y + 30, caption, 17, MUTED)
        if rung["key"] == "R1" and "DER-9167" in data["nodes"]:
            junction = _record(svg, data["nodes"]["DER-9167"])
            _path(junction, f"M227 {y-5} h15 m10 0 h15 M293 {y} l14 -12 14 12", GREEN, 2)
            for cx, dy in [(227, -5), (242, -5), (252, -5), (267, -5), (293, 0), (307, -12), (321, 0)]:
                _element(junction, "circle", cx=cx, cy=y + dy, r=2.8, fill=GREEN)
            _text(junction, 334, y, "Do the edges meet?", 15, GREEN)
        if rung["key"] in ("R3", "R4"):
            sheet = "succession" if rung["key"] == "R3" else "information"
            companion = _link(svg, f"reconstruction_{sheet}_wall.svg", f"Open the {rung['name']} wall sheet")
            _text(companion, 390, y, "Wall sheet →", 15, GREEN, text_anchor="middle")
        if i < len(rungs) - 1:
            _path(svg, f"M107 {y+47} H619", RULE, 0.65)

    # Host question
    nodes = data["nodes"]
    incoming = [e for e in data["edges"] if e["to"] == "OWE-200"]
    kinds = {e["from"]: e["kind"] for e in incoming}
    if len(kinds) != len(incoming) or kinds.keys() != HOST_INPUTS.keys():
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "Review the six recorded inputs to OWE-200"))
    if nodes["OWE-200"]["status_detail"] != "OPEN_PROOF_OBLIGATION":
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "Review the status and interpretation of OWE-200"))
    _text(svg, 679, 213, "Where distinction stops", 37, family=SERIF)
    _text(svg, 680, 242, "Every incoming edge to OWE-200, with its recorded role", 18, MUTED)
    for (key, (title, price)), y, port in zip(HOST_INPUTS.items(), range(294, 720, 80), [434, 455, 476, 497, 518, 539]):
        node = _record(svg, nodes[key])
        _text(node, 680, y, key, 15, MUTED, MONO, font_weight="bold")
        _text(node, 808, y + 1, title, 24, family=SERIF)
        _text(node, 681, y + 28, price, 18)
        _path(svg, f"M681 {y+45} H1170", RULE, 0.65)
        _, color, dash = EDGE_STYLE[kinds[key]]
        edge = _path(svg, f"M1191 {y+1} C1281 {y+1} 1301 {port} 1387 {port}", color, 2.5, stroke_dasharray=dash or "none")
        _element(edge, "title").text = f"{key} {kinds[key]} OWE-200"
        _element(svg, "circle", cx=1191, cy=y + 1, r=4, fill=color)
        _element(svg, "path", d=f"M1380 {port-4} l9 4 -9 4 z", fill=color)
    target = _record(svg, nodes["OWE-200"])
    _rect(target, 1390, 354, 351, 307, "#f6e7d5", rx=7, stroke=RUST, stroke_width=1.8)
    _text(target, 1415, 387, "OWE-200   /   OPEN", 16, RUST, MONO, font_weight="bold")
    _text(target, 1413, 433, "The host question", 31, family=SERIF)
    for i, line in enumerate(["Which principles hold in", "choice-free Lean 4?"]):
        _text(target, 1415, 472 + 27 * i, line, 22)
    _text(target, 1415, 531, "EM · WLEM · BoolComp", 15, RUST, MONO)
    _text(target, 1415, 553, "UniqueChoiceBool · UniqueChoice", 15, RUST, MONO)
    _path(target, "M1415 570 H1716", "#c6ab91")
    for i, line in enumerate(["A separation argument needs", "a sound interpretation of the", "intended rules in its model."]):
        _text(target, 1415, 597 + i * 23, line, 18, MUTED)
    for x, (label, color, dash) in zip([680, 940, 1290], EDGE_STYLE.values()):
        _path(svg, f"M{x} 750 h48", color, 2.5, stroke_dasharray=dash or "none")
        _text(svg, x + 59, 755, label, 16, MUTED)

    # Next band
    r3 = [row for row in steps if row["rung"] == "R3"]
    priced = sum(len(json.loads(row["priced_intermediate_steps"])) for row in r3)
    _rect(svg, 0, 793, 1800, 192, "#e5ece3")
    panels = [
        ("R3  /  COMPANION SHEET", "When does a step count?", "reconstruction_succession_wall.svg", [
            f"{len(r3)} records and {priced} priced steps. See the three",
            "counterexamples for counting and the separate",
            "price of generating a fresh event.",
        ]),
        ("FINITE QM  /  SOURCE GRAPH", "Read the imported routes", "reconstruction_map.html#tfqm", [
            f'{len(data["tfqm"]["graph"]["nodes"]):,} nodes and {len(data["tfqm"]["graph"]["routes"]):,} routes. Each route needs all',
            "its inputs. Routes to the same output are alternatives.",
            "Parent links trace the source record's reading order.",
        ]),
        ("OWE-200  /  FORK CALCULATION", "A quotient rule survives", FORK_TASK, [
            "Lifting commutes with a change of context on",
            "the fork. The left-only atom has no Boolean",
            "classifier. Transfer to Lean syntax stays open.",
        ]),
    ]
    for x, (label, title, href, lines) in zip([59, 623, 1196], panels):
        node = _link(svg, href, title)
        _text(node, x, 826, label, 14, GREEN, MONO, letter_spacing=".7", font_weight="bold")
        _text(node, x - 1, 873, title, 31, family=SERIF)
        for j, line in enumerate(lines):
            _text(node, x, 911 + 24 * j, line, 18)
    for x in (593, 1165):
        _path(svg, f"M{x} 819 V958", RULE)

    # Full register
    _text(svg, 58, 1032, "The full register", 32, family=SERIF)
    _text(svg, 323, 1031, "One square per native or TFQM node", 17, MUTED)
    for x, label, color in [
        (798, "Checked / discharged", GREEN),
        (1037, "Open obligation", RUST),
        (1241, "Supplied / priced / conditional", GOLD),
        (1593, "Other status", OTHER),
    ]:
        _rect(svg, x, 1018, 12, 12, color)
        _text(svg, x + 21, 1030, label, 15)
    groups: dict[str, list[dict[str, Any]]] = {name: [] for name in ["Seven rungs", "Other bands", "Recovered intake", "Unplaced"]}
    assignments = data["spine"]["assignments"]
    for key, node in data["nodes"].items():
        place = assignments.get(key)
        if place is None:
            group = "Unplaced"
        elif place == "B-INTAKE":
            group = "Recovered intake"
        elif place.startswith("R"):
            group = "Seven rungs"
        else:
            group = "Other bands"
        groups[group].append(node)
    groups["TFQM source"] = data["tfqm"]["graph"]["nodes"]
    columns = sum(math.ceil(len(g_nodes) / 10) for g_nodes in groups.values())
    gap = 34
    pitch = (1682 - (len(groups) - 1) * gap) / columns
    x_pos = 59.0
    for name, g_nodes in groups.items():
        _text(svg, x_pos, 1071, f"{name} · {len(g_nodes):,}", 16, font_weight="bold")
        foreign = name == "TFQM source"
        for i, node in enumerate(g_nodes):
            col, row = divmod(i, 10)
            if foreign:
                anchor = _link(svg, "reconstruction_map.html#tfqm/node/" + node["id"], "TFQM · " + node["id"] + " · " + node["status"])
                color = _source_color(node["status"])
            else:
                anchor = _record(svg, node)
                color = _record_color(node["status_detail"])
            _rect(anchor, round(x_pos + col * pitch, 2), round(1085 + row * pitch, 2), round(pitch - 0.65, 2), round(pitch - 0.65, 2), color)
        opened = sum(n["status"] == "OPEN" for n in g_nodes) if foreign else sum(n["status_detail"] == "OPEN_PROOF_OBLIGATION" for n in g_nodes)
        _text(svg, x_pos, 1141, f"{opened:,} open", 14, RUST, MONO)
        x_pos += math.ceil(len(g_nodes) / 10) * pitch + gap
    _path(svg, "M59 1149 H1741", RULE)
    _text(svg, 59, 1178, "DAG " + data["dag_revision"][:12] + "   /   claims " + data["revision"][:12] + "   /   TFQM " + data["tfqm"]["revision"][:12], 14, MUTED, MONO)
    queue = _link(svg, "reconstruction_map.html#new-results", "Browse the new native results")
    _text(queue, 890, 1178, "Browse new native results →", 16, GREEN, text_anchor="middle")
    files = _link(svg, "derivation_files.html", "Search current and earlier paths")
    _text(files, 1200, 1178, "Browse DAG files →", 16, GREEN, text_anchor="middle")
    _text(svg, 1741, 1178, "36 × 24 in   ·   Select a square to inspect its record.", 15, MUTED, text_anchor="end")
    return Ok(svg)


def build_succession_svg(data: dict[str, Any], steps: list[dict[str, str]]) -> Result[ET.Element, Refusal]:
    svg = _new_poster(
        "When does a step count? · Succession",
        "Counting with three explicit clauses, a counterexample to each, and the separate terms for acquiring a fresh event.",
    )
    rows = [r for r in steps if r["rung"] == "R3"]
    if {r["dag_id"] for r in rows} != {k for k, g in data["spine"]["assignments"].items() if g == "R3"}:
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "Rebuild the complete R3 walkthrough before printing"))
    parts = sum(len(json.loads(row["priced_intermediate_steps"])) for row in rows)
    nodes = data["nodes"]

    def lines(parent: ET.Element, x: Any, y: Any, values: list[str], size: int = 19, color: str = INK) -> None:
        for i, line in enumerate(values):
            _text(parent, x, y + 27 * i, line, size, color)

    def node(parent: ET.Element, x: Any, y: Any, label: str, fill: str = PAPER) -> None:
        _element(parent, "circle", cx=x, cy=y, r=20, fill=fill, stroke=INK, stroke_width=2)
        _text(parent, x, y + 6, label, 17, family=MONO, text_anchor="middle")

    def arrow(parent: ET.Element, x1: Any, y1: Any, x2: Any, y2: Any) -> None:
        _path(parent, f"M{x1} {y1} L{x2} {y2}", GREEN, 2.5, marker_end="url(#step-arrow)")

    marker = _element(_element(svg, "defs"), "marker", id="step-arrow", markerWidth=6, markerHeight=6, refX=5, refY=3, orient="auto", viewBox="0 0 6 6")
    _element(marker, "path", d="M0 0 L6 3 L0 6 Z", fill=GREEN)
    _rect(svg, 0, 0, 1800, 157, INK)
    _text(svg, 59, 39, "OMEGA CODEX   /   R3   /   SUCCESSION", 16, "#a7cbbc", MONO, letter_spacing="1.5")
    _text(svg, 55, 111, "When does a step count?", 69, "#fff9e8", SERIF)
    _text(svg, 60, 141, "Start with the two ends of U0. Follow one supplied step.", 20, "#d9e6d9")
    _text(svg, 1738, 94, f"{len(rows)} records  ·  {parts} priced steps", 25, "#fff9e8", SERIF, text_anchor="end")
    _text(svg, 1738, 125, "COMPANION TO THE SEVEN-RUNG MAP", 14, "#b9d6ca", MONO, text_anchor="end")
    for x in (615, 1181):
        _path(svg, f"M{x} 193 V510", RULE)
    x_positions = (60, 647, 1213)
    panels = [
        ("OWE-203", "Start with the swap", ["The partner exchanges the two ends.", "After two swaps the same site returns.", "A third visit can be counted as a visit."]),
        ("DER-500", "Count a supplied step", ["Supply an origin and a step. Iteration", "gives the unique origin- and step-preserving", "map from the host naturals."]),
        ("DER-500", "Recover the naturals", ["Injectivity and a fresh origin separate counts.", "Induction reaches the whole carrier.", "Together they make iteration bijective."]),
    ]
    for index, (x, (key, title, body)) in enumerate(zip(x_positions, panels)):
        a = _record(svg, nodes[key])
        _text(a, x, 212, key, 16, GREEN, MONO, font_weight="bold")
        _text(a, x, 259, title, 34, family=SERIF)
        if index == 0:
            node(a, x + 120, 342, "a")
            node(a, x + 304, 342, "b")
            for shape in (f"M{x+139} 333 Q{x+211} 284 {x+285} 332", f"M{x+286} 352 Q{x+211} 401 {x+139} 352"):
                _path(a, shape, GREEN, 2.5, marker_end="url(#step-arrow)")
        else:
            labels = ["o", "s o", "s²o"] if index == 1 else ["0", "1", "2"]
            for i, label in enumerate(labels):
                px = x + 68 + 123 * i
                node(a, px, 342, label)
                arrow(a, px + 23, 342, px + 95, 342)
            _text(a, x + 438, 350, "…", 30, MUTED)
        lines(a, x, 425, body)
    _rect(svg, 0, 537, 1800, 350, "#e5ece3")
    _text(svg, 59, 583, "Drop one clause. What goes wrong?", 34, family=SERIF)
    _text(svg, 1738, 581, "Each fixture keeps the other two clauses of DER-500.", 18, MUTED, text_anchor="end")
    examples = [
        ("INJECTIVE STEP", "Two counts merge", "0 → 1 ↺", ["On the Boolean tail, 0 steps to 1 and 1 stays there.", "The origin is fresh and both states are reached.", "Counts one and two now name the same state."]),
        ("FRESH ORIGIN", "The orbit closes", "0 → 1 → 0", ["The swap is injective and the origin reaches both", "ends. A positive count returns to zero.", "A counted step can undo an earlier one."]),
        ("INDUCTION", "A second chain is missed", "0 → 1 → …       0′ → 1′ → …", ["Two disjoint successor chains have an injective", "step and a fresh origin on the first chain.", "No iterate from that origin reaches the other."]),
    ]
    for x, (clause, title, scheme, body) in zip(x_positions, examples):
        a = _record(svg, nodes["DER-500"])
        _text(a, x, 634, clause, 15, RUST, MONO, font_weight="bold")
        _text(a, x, 676, title, 29, family=SERIF)
        _text(a, x, 735, scheme, 27, GREEN, MONO)
        lines(a, x, 786, body, 18)
    for x in (615, 1181):
        _path(svg, f"M{x} 616 V856", RULE)
    bills = [
        ("OWE-07", "What produces the next event?", ["An order, allocator or active dynamics supplies motion.", "A symmetric unary update fixes each anonymous site", "when a third site is available for every distinct pair."]),
        ("OWE-250", "What carries the history?", ["Reflected W-codes construct the counter and histories", "without host Nat or List as construction inputs.", "The Lean host and the reflected floor are supplied."]),
        ("OWE-251", "What makes it executable?", ["On a minimal abstract carrier, a computable inverse", "on the right of iteration costs decidable equality.", "Injectivity and freshness then support recursion."]),
    ]
    for x, (key, title, body) in zip(x_positions, bills):
        a = _record(svg, nodes[key])
        _text(a, x, 942, key + "   /   " + nodes[key]["status_detail"].split("_")[0], 15, GREEN, MONO, font_weight="bold")
        _text(a, x, 988, title, 27, family=SERIF)
        lines(a, x, 1032, body, 18)
    _path(svg, "M60 1141 H1740", RULE)
    a = _link(svg, "reconstruction_wall.svg", "Return to the seven-rung wall map")
    _text(a, 60, 1176, "←  Seven-rung wall map", 17, GREEN)
    clock = _record(svg, nodes["OWE-3095"])
    _text(clock, 900, 1176, "A worked interval · OWE-3095", 17, GREEN, text_anchor="middle")
    _text(svg, 1740, 1176, "36 × 24 in   ·   DAG " + data["dag_revision"][:12] + "   /   claims " + data["revision"][:12], 14, MUTED, MONO, text_anchor="end")
    return Ok(svg)


def build_information_svg(data: dict[str, Any], steps: list[dict[str, str]]) -> Result[ET.Element, Refusal]:
    rows = [r for r in steps if r["rung"] == "R4"]
    if not rows or any(row["record_view"] != "priced walkthrough" for row in rows):
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "Rebuild the complete R4 walkthrough before printing"))
    priced = sum(len(json.loads(row["priced_intermediate_steps"])) for row in rows)
    svg = _new_poster(
        "What can the report tell you? · Information",
        "Two states have one report and different targets. Read the price of an exact answer, a bounded error, and a partition learned by asking questions.",
    )
    nodes = data["nodes"]
    _rect(svg, 0, 0, 1800, 157, INK)
    _text(svg, 59, 40, "OMEGA CODEX   /   R4   /   INFORMATION", 16, "#a7cbbc", MONO, letter_spacing="1.5")
    _text(svg, 56, 111, "What can the report tell you?", 64, "#fff9e8", SERIF)
    _text(svg, 60, 141, "Two listed states. One shared report. Three ways to ask what survives.", 20, "#d9e6d9")
    _text(svg, 1738, 94, f"{len(rows)} records  ·  {priced} priced steps", 25, "#fff9e8", SERIF, text_anchor="end")
    _text(svg, 1738, 125, "COMPANION TO THE SEVEN-RUNG MAP", 14, "#b9d6ca", MONO, text_anchor="end")

    _text(svg, 60, 215, "What the observer receives", 35, family=SERIF)
    _text(svg, 60, 252, "A and B give the same report r. A report-only decoder must give them the same answer.", 22)
    for x, label in [(90, "LISTED STATE"), (370, "REPORT"), (650, "TARGET")]:
        _text(svg, x, 310, label, 15, MUTED, MONO)
    for i, (state, target_val) in enumerate([("A", "2"), ("B", "6")]):
        y = 333 + i * 73
        _rect(svg, 62, y, 735, 60, "#e5ece3", rx=6)
        for x, label in [(90, state), (370, "r"), (650, target_val)]:
            _text(svg, x, y + 40, label, 32, INK, MONO)
    _path(svg, "M866 290 V474", RULE)
    _text(svg, 940, 312, "The range hidden in r", 27, family=SERIF)
    for x, n in [(985, 2), (1296, 4), (1607, 6)]:
        _text(svg, x, 389, str(n), 34, GREEN if n == 4 else INK, MONO, text_anchor="middle")
        _path(svg, f"M{x} 404 v16", INK, 2)
    _path(svg, "M985 412 H1607", INK, 2)
    _text(svg, 1141, 450, "2 units", 20, MUTED, text_anchor="middle")
    _text(svg, 1452, 450, "2 units", 20, MUTED, text_anchor="middle")

    _rect(svg, 0, 515, 1800, 273, "#e5ece3")
    tasks = [
        ("DER-11", "Exact answer from r", "Impossible", ["The decoder has one output for r.", "It would have to equal both 2 and 6."]),
        ("DER-219", "Smallest worst-case error", "2 units", ["Guess 4. Both errors are 2. Any guess", "closer to one end is farther from the other."]),
        ("DER-209", "Extra record for exact recovery", "1 bit", ["Send 0 for A and 1 for B. The two possible", "targets need two distinguishable messages."]),
    ]
    for x, (key, title, answer, body) in zip((60, 652, 1220), tasks):
        a = _record(svg, nodes[key])
        _rect(a, x - 10, 539, 517, 228, "transparent", pointer_events="all")
        _text(a, x, 559, key, 16, GREEN, MONO, font_weight="bold")
        _text(a, x, 607, title, 29, family=SERIF)
        _text(a, x, 671, answer, 43, INK, SERIF)
        for i, line in enumerate(body):
            _text(a, x, 721 + 25 * i, line, 19)
    for x in (614, 1182):
        _path(svg, f"M{x} 550 V757", RULE)

    _text(svg, 60, 850, "How many questions recover a partition?", 35, family=SERIF)
    _text(svg, 60, 890, "Given three labelled items, ask whether a pair is equal. Count the most questions needed to identify the whole partition.", 20)
    partition_tasks = [
        ("DER-122", "Any partition", "3 questions", ["Five partitions are possible. Two yes/no", "answers cover at most four. Test all three pairs."]),
        ("DER-14850", "At most two classes", "2 questions", ["Four partitions remain. Ask about AB and AC.", "If both differ, B and C must be equal."]),
        ("DER-171", "Exactly three classes", "0 questions", ["Each of the three items must stand alone.", "The promise already fixes the partition."]),
    ]
    for x, (key, title, answer, body) in zip((60, 652, 1220), partition_tasks):
        a = _record(svg, nodes[key])
        _rect(a, x - 10, 913, 517, 204, "transparent", pointer_events="all")
        _text(a, x, 946, title, 25, family=SERIF)
        _text(a, x, 1002, answer, 36, GREEN, family=SERIF)
        _text(a, x, 1042, body[0], 18)
        _text(a, x, 1067, body[1], 18)
        _text(a, x, 1104, key, 14, MUTED, MONO)
    _path(svg, "M60 1140 H1740", RULE)
    a = _link(svg, "reconstruction_wall.svg", "Return to the seven-rung wall map")
    _text(a, 60, 1176, "←  Seven-rung wall map", 17, GREEN)
    a = _record(svg, nodes["OWE-16"])
    _text(a, 855, 1176, "Open in R4 · What fixes the scalar embedding? · OWE-16", 17, RUST, text_anchor="middle")
    _text(svg, 1740, 1176, "36 × 24 in   ·   DAG " + data["dag_revision"][:12] + "   /   claims " + data["revision"][:12], 14, MUTED, MONO, text_anchor="end")
    return Ok(svg)


def serialize_screen_and_print_svg(svg: ET.Element) -> tuple[bytes, bytes]:
    """Return (screen_svg_xml_bytes, stripped_print_svg_bytes)."""
    ET.indent(svg)
    screen_buf = io.BytesIO()
    ET.ElementTree(svg).write(screen_buf, encoding="utf-8", xml_declaration=True)
    style_el = svg.find(f"{{{SVG_NS}}}style")
    if style_el is not None:
        svg.remove(style_el)
    for anchor in svg.iter(f"{{{SVG_NS}}}a"):
        anchor.tag = f"{{{SVG_NS}}}g"
        anchor.attrib.clear()
    print_bytes = ET.tostring(svg, encoding="utf-8")
    return screen_buf.getvalue(), print_bytes

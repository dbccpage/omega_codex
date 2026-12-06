"""Build WALK_INDEX.md from the step notes. AuthorityEffect: None.

    python _build_walk_index.py            # write the index
    python _build_walk_index.py --check    # verify, write nothing

--check regenerates in memory and compares against the committed
WALK_INDEX.md, exiting 1 on any difference. Without it, the index and
the notes it claims to be generated from can drift silently, and the
file's own footer -- "Generated from the step notes' Invariant blocks"
-- keeps reading as authoritative while it goes stale.
"""

import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parent

lean_rel = "lean4/genx/_work_review_queue/grok_pd_night_20260814"


def _repo_root() -> Path:
    """Walk up for the repo marker rather than counting parents.

    WITHDRAWN: lean_dir was an absolute path into one user's checkout,
    r"C:\\Users\\a343o\\source\\repos\\CODA\\lean4\\genx\\...". Anywhere
    else that directory does not exist, lean_dir.glob() returns empty
    for every id, and lean_for() answers with the em-dash placeholder --
    so the index regenerates saying no candidate Lean exists at all,
    which is indistinguishable from a genuine "no evidence yet". A
    hardcoded path that fails silently into a plausible answer is worse
    than one that raises.

    Counting parents was the other tempting fix and is also wrong:
    regen_encyclopedia.py hardcoded parents[3], was moved one level
    deeper, and resolved its root to the wrong directory. Search for the
    marker so the script survives being moved.
    """
    here = Path(__file__).resolve()
    for candidate in here.parents:
        if (candidate / "CLAUDE.md").is_file() and (candidate / ".git").exists():
            return candidate
    raise SystemExit(
        "cannot locate the repository root (looked for CLAUDE.md beside "
        f".git in every parent of {here}). Refusing to guess."
    )


REPO = _repo_root()
lean_dir = REPO / lean_rel
if not lean_dir.is_dir():
    raise SystemExit(
        f"candidate-Lean directory not found: {lean_dir}\n"
        "Refusing to run: every Lean cell would silently render as an "
        "em-dash, and the index would claim no candidate Lean exists."
    )

TRUNK = {
    "B001", "B002", "B003", "B004", "B005", "B006", "B007", "B008",
    "B009", "B010", "B011", "B012", "B013", "B014", "B015", "B016",
    "E001", "E003", "E004", "E005", "E006", "E007", "E008", "E009",
    "E010", "E011", "E012", "E013", "E014", "E017", "E018", "E019",
    "E020", "E021", "E024",
    "D014",
    "J001", "J011",
}

NAMES = {
    "B001": "raw mark",
    "B002": "presentation",
    "B003": "zero relation",
    "B004": "make zero a function",
    "B005": "laws independent",
    "B006": "least equivalence",
    "B007": "function matches relation",
    "B008": "quotient",
    "B009": "difference descends",
    "B010": "observable descends",
    "B011": "finite window",
    "B012": "maps of presentations",
    "B013": "positive apartness",
    "B014": "apartness ≠ zero",
    "B015": "apartness needs an observer",
    "B016": "apartness is not a quotient",
    "C001": "no free orientation",
    "C002": "oriented generators",
    "C003": "paths",
    "C004": "optional inverses",
    "C005": "additive completion",
    "C006": "cells by degree",
    "C007": "faces",
    "C008": "face laws",
    "C009": "chains",
    "C010": "linear boundary",
    "C011": "boundary squared zero",
    "C012": "cochains",
    "D001": "closed vs exact",
    "D002": "cohomology class",
    "D003": "cochain as a difference",
    "D004": "finite coordinates",
    "D005": "choose coefficients",
    "D006": "three leftover kinds",
    "D007": "gauge action",
    "D008": "gauge quotient",
    "D009": "section is extra",
    "D010": "weighted ranking",
    "D011": "best ranking exists?",
    "D012": "ranking zero iff exact",
    "D013": "closure test",
    "D014": "three obstruction words",
    "D015": "descend the next map",
    "D016": "class = kernel on quotient",
    "E001": "equality as difference",
    "E002": "subtraction as difference",
    "E003": "fiber of a report",
    "E004": "section of a report",
    "E005": "fiber quotient = report",
    "E006": "idempotent from split",
    "E007": "ambient motion",
    "E008": "escape leftover",
    "E009": "stays on the section?",
    "E010": "looks the same after Zero",
    "E011": "fiber-preserving motion",
    "E012": "unique descended motion",
    "E013": "selected report map",
    "E014": "selected map is descent iff",
    "E015": "discrete monoid action",
    "E016": "composition leftover",
    "E017": "escape with descent",
    "E018": "no escape, still no descent",
    "E019": "motion without leftover",
    "E020": "hidden state breaks compose",
    "E021": "keep six words apart",
    "E022": "descend the action",
    "E023": "descent kills compose leftover",
    "E024": "class map as report",
    "E025": "split an idempotent",
    "F001": "poset cover",
    "F002": "fibers on a cover",
    "F003": "section and edge spaces",
    "F004": "edge defect map",
    "F005": "defect bound",
    "F006": "raw edge tally",
    "F007": "leftover → cochain",
    "F008": "repair map",
    "F009": "repair quotient",
    "F010": "in image vs near image",
    "F011": "higher differential",
    "F012": "strict completion",
    "F013": "curvature = d1 d0",
    "F014": "payload loses curvature",
    "G001": "observer family",
    "G002": "joint kernels",
    "G003": "observer passivity",
    "G004": "all-green",
    "G005": "coverage enough",
    "G006": "three-patch gap",
    "G007": "necessity still open",
    "G008": "visibility ≠ quotient leftover",
    "G009": "replica diagnostics",
    "G010": "singleton split",
    "G011": "calibrated sum",
    "G012": "weighted ranking form",
    "G013": "weights follow labels",
    "G014": "drop-one axiom models",
    "G015": "primal-dual certificate",
    "G016": "disconnected repairs",
    "G017": "tallies and verdicts",
    "G018": "edgewise missed mass",
    "G019": "every edge watched",
    "G020": "watched gauge may lie",
    "G021": "no recovery modulus",
    "G022": "detector adequacy",
    "G023": "Hilbert envelope is extra",
    "G024": "replica axiom consequences",
    "G025": "RE1 before calibration",
    "G026": "RE2 countermodel",
    "G027": "RE4 countermodel",
    "G028": "repairable mass unnamed",
    "G029": "certificate binds Phi",
    "G030": "graph matching bound",
    "H001": "normed host",
    "H002": "metric leftover",
    "H003": "transfer bound",
    "H004": "product-map constants",
    "H005": "Banach host",
    "H006": "retracted velocity",
    "H007": "chart not affine",
    "H008": "curvature → chart",
    "H009": "three Taylor tiers",
    "H010": "affine countermodels",
    "H011": "differential ceiling",
    "H012": "semigroup + generator",
    "H013": "retraction + chart",
    "H014": "continuous selected family",
    "H015": "continuous compose leftover",
    "H016": "identity on section, leaves host",
    "H017": "first-order leftover",
    "H018": "second-order leftover",
    "H019": "cubic remainder",
    "H020": "flat parallel tensor",
    "H021": "compose leftover coefficient",
    "H022": "not a memory kernel",
    "I000": "trace-norm units",
    "I001": "finite quantum host",
    "I002": "product-state retraction",
    "I003": "tangent projection",
    "I004": "normal escape rate",
    "I005": "support-counted bounds",
    "I006": "one-end terms tangent",
    "I007": "residual derivatives",
    "I008": "second-derivative bound",
    "I009": "short-time lower bound",
    "I010": "half-slope window",
    "I011": "active-edge sum",
    "I012": "three examples stay three",
    "I013": "honest quantum Lean",
    "I014": "real commutator rejected",
    "I015": "quantum ceiling",
    "I016": "product map not a channel",
    "I017": "CPTP does not pick the metric",
    "I018": "uniform family density",
    "I019": "global vs edge tally open",
    "I020": "Lieb–Robinson not used",
    "I021": "two-qubit example",
    "I022": "TFIM edge rate",
    "I023": "TFIM incident norm",
    "I024": "assemble quantum endpoint",
    "I025": "double-commutator is scalar",
    "I026": "constants are arithmetic",
    "I027": "quantum builds alone",
    "I028": "matching → disjoint edges",
    "I029": "Pinsker import",
    "I030": "total-correlation bound",
    "J001": "one spine module",
    "J002": "kernel has no reverse deps",
    "J003": "quarantine false shells",
    "J004": "matching claim repaired",
    "J005": "golden fixtures",
    "J006": "mutation gate",
    "J007": "one claim, one evidence",
    "J008": "paper trunk first",
    "J009": "novelty vs stock math",
    "J010": "release receipt",
    "J011": "smallest publishable unit",
    "J012": "admit one branch at a time",
    "J013": "branches build apart",
    "J014": "every paper claim once",
    "J015": "scalar sharp bound rejected",
    "J016": "fake Pinsker rejected",
    "J017": "k-local skeleton rejected",
    "J018": "l1 uniqueness-by-definition rejected",
    "J019": "bridge shells rejected",
}


def step_id(name: str) -> str:
    return name.split("_", 1)[0]


def lean_for(sid: str) -> str:
    hits = sorted(lean_dir.glob(f"{sid}_*.lean"))
    if not hits:
        return "—"
    return f"`{lean_rel}/{hits[0].name}`"


def role_of(sid: str) -> str:
    if sid in TRUNK:
        return "trunk"
    if sid in {"J015", "J016", "J017", "J018", "J019", "I014"}:
        return "rejected"
    if sid == "I020":
        return "superseded"
    if sid.startswith(("C", "D", "F", "G", "H", "I")):
        return "optional"
    if sid.startswith("J"):
        return "audit"
    if sid.startswith("E"):
        return "trunk-adjacent"
    return "other"


STEP_NOTE = re.compile(r"^[BCDEFGHIJ]\d{3}_.+\.md$")


def parse_notes() -> list[dict]:
    rows = []
    for p in sorted(root.glob("[BCDEFGHIJ]*.md")):
        if not STEP_NOTE.match(p.name):
            continue
        text = p.read_text(encoding="utf-8")
        if "**Evidence status:**" not in text:
            continue
        sid = step_id(p.name)
        inv = ""
        if "## Invariant" in text:
            inv = text.split("## Invariant", 1)[1].split("##", 1)[0].strip()
            inv = " ".join(inv.split())
        status = ""
        for line in text.splitlines():
            if "Evidence status" in line and "`" in line:
                status = line.split("`")[1]
                break
        rows.append(
            {
                "id": sid,
                "note": p.name,
                "name": NAMES.get(sid, sid),
                "inv": inv,
                "status": status,
                "role": role_of(sid),
                "lean": lean_for(sid),
            }
        )
    return rows


HEADER = """# Walk index — from a raw difference to the projection toolkit

This is a working index, not a finished proof that the list is complete.
Every row is one lift in the symbol game: a name, an invariant, the note,
and the candidate Lean from the 2026-08-18 night walk.

The machine this is for only gets two jobs after a leftover is named:
clear it, or add structure and write that down. The index is how it
shrinks a search. Names here are working names, not library names.

**AuthorityEffect:** None. Candidate Lean is not estate close. A003
admitted Lean is the J011 import closure (27 modules), gated by
four lists (pin, files, imports, `J011Admitted` lake roots).
Deleted 205/24 estates are not re-measured.

House root:
`C:\\Users\\a343o\\source\\repos\\CODA\\coda_university\\`

Folder for these step notes (not a paper):
`coda_research/_support/projection_obstruction_primitive_difference_walk/`

The paper at the far end of this walk:
`coda_research/002_projection_obstruction/000_projection_obstruction/projection_obstruction.md`

This paper’s Lean and Python (including report-cannot-authorize). These
are the real theorems, not the warehouse stubs:
`coda_research/002_projection_obstruction/000_projection_obstruction/lean4/`
`coda_research/002_projection_obstruction/000_projection_obstruction/code/`

Candidate Lean for every B–J id:
`C:\\Users\\a343o\\source\\repos\\CODA\\lean4\\genx\\_work_review_queue\\grok_pd_night_20260814\\`

Warehouse stubs after PR #25 (each proves `True`; not evidence):
`C:\\Users\\a343o\\source\\repos\\CODA\\lean4\\coda_research\\`

The sealed first experiment (do not edit):
`C:\\Users\\a343o\\source\\repos\\19L57G1` — `prompt/`, `paper/`, `code/`,
`lean4/Derivation/`, `artifacts/`

---

## How to read a row

- **trunk** — the forced walk. Do these in order. A later row may not
  pretend an earlier choice was free.
- **trunk-adjacent** — same language as the trunk, not required to
  reach the projection theorem.
- **optional** — a later host. Import it only when a leftover demands
  that structure. Do not say the raw mark chose it.
- **audit** — publication and hygiene. Not a lift.
- **rejected / superseded** — keep the fence. Do not rebuild.

Estate notes still say `OPEN` unless a later pass closes them. Last
week’s walk only showed the candidate Lean matches the obligation.

---

## Housekeeping at the front (A)

These are not lifts. They are “do we still have the files.”

| Step | What it is | Invariant | Status |
| --- | --- | --- | --- |
| A001 | Freeze one snapshot of the source | Same bytes at that snapshot | replayed (`anomalonpy@da93e272`, 324 hashes; sealed pin `19L57G1@de080af`) |
| A002 | File lists match the folders | List = disk | replayed on the old `lean4/research_programs/` tree, which PR #25 deleted |
| A003 | Every listed Lean file builds, or is named as not building | A missing file cannot silently drop out | J011 four-list of 27 (pin, files, imports, `J011Admitted` lake roots). `lake build J011Admitted`. Deleted 205/24 estates not re-measured. |

A004–A013 are more of the same kind: names, axioms, authority, what you
are allowed to claim. Not the symbol game.

---

## The forced walk (B, then E, then J)

Read top to bottom.

"""


FOOTER = """
---

## Toolkit this walk hands the engine

After the forced walk, the engine is allowed these moves and no others
until a leftover forces a new lift:

- name a leftover
- project / retract
- split a carrier along a report
- pick a gauge (ranking is a choice; “is it zero” is not)
- repair, or refuse and add structure
- lift to the next complex only when the last step demanded it
- write down which move it took

That is the search shrinker. Solving is what is left when most moves
are illegal.

Optional letters C, D, F, G, H, I are later hosts, not derivations of
quantum mechanics, gravity, or a preferred complex.

---

## J008 / J011

The estate paper stays as written (v6.2). J008 is declined
(`SUPERSEDED`). `PAPER_OVERCLAIMS_CANDIDATE` is withdrawn as a
charge against that paper.

The support unit for the report-fiber / split / descent-iff /
six-predicate chain is [J011_mini_spine.md](J011_mini_spine.md).
It does not replace the estate paper.

---

## Status of this index

- Generated from the step notes’ `## Invariant` blocks.
- Candidate Lean paths point at the 2026-08-18 night walk.
- A003 admitted set is the J011 import closure (27 modules). Ledgers, encyclopedia, and warehouse Lean stubs
  are Claude. Do not collide.
- This file does not prove the list is every possible lift.
"""


def table(rows: list[dict]) -> str:
    lines = [
        "| Step | Name | Role | Invariant | Note | Lean |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for r in rows:
        inv = r["inv"].replace("|", "\\|")
        note = f"`{r['note']}`"
        if r["id"] == "J011":
            note = f"`{r['note']}`; [J011_mini_spine.md](J011_mini_spine.md)"
        lines.append(
            f"| {r['id']} | {r['name']} | {r['role']} | {inv} | {note} | {r['lean']} |"
        )
    return "\n".join(lines)


def main() -> None:
    rows = parse_notes()
    by_letter: dict[str, list[dict]] = {}
    for r in rows:
        by_letter.setdefault(r["id"][0], []).append(r)

    sections = [HEADER]
    titles = {
        "B": "B — raw mark, zero, quotient, apartness",
        "C": "C — optional: orientation, paths, cells (not forced)",
        "D": "D — optional: leftover on a complex (D014 is trunk)",
        "E": "E — projection. End of the forced spine",
        "F": "F — optional: covering edges",
        "G": "G — optional: many observers",
        "H": "H — optional: smooth hosts",
        "I": "I — optional: finite quantum host (import, not a derivation of QM)",
        "J": "J — one spine you can publish, plus audit fences",
    }
    for letter in "BCDEFGHIJ":
        sections.append(f"### {titles[letter]}\n")
        sections.append(table(by_letter[letter]))
        sections.append("")
    sections.append(FOOTER)
    out = root / "WALK_INDEX.md"
    fresh = "\n".join(sections)

    if "--check" in sys.argv:
        if not out.exists():
            raise SystemExit(f"{out.name} does not exist; run without --check")
        committed = out.read_text(encoding="utf-8")
        if committed == fresh:
            print(f"WALK_INDEX.md matches the notes  rows={len(rows)}")
            return
        # Name the first differing line: "they differ" sends a reader
        # diffing 350 lines by hand.
        a, b = committed.splitlines(), fresh.splitlines()
        at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y),
                  min(len(a), len(b)))
        raise SystemExit(
            f"WALK_INDEX.md is stale: it differs from a fresh build.\n"
            f"  first difference at line {at + 1}\n"
            f"    committed: {(a[at] if at < len(a) else '<end of file>')[:100]}\n"
            f"    fresh:     {(b[at] if at < len(b) else '<end of file>')[:100]}\n"
            f"  committed {len(a)} lines, fresh {len(b)} lines\n"
            "Run without --check to regenerate."
        )

    out.write_text(fresh, encoding="utf-8", newline="\n")
    print(f"wrote {out} rows={len(rows)}")


if __name__ == "__main__":
    main()

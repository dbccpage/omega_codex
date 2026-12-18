#!/usr/bin/env python3
"""Mechanically generated census for ANA-051 `lean/reconstructed/` (PR #1508).

AuthorityEffect: None.  Stdlib only, deterministic, no network.

Method (exactly what is counted, nothing more):
  * Modules: every `*.lean` file in this directory.
  * Physical lines: newline-terminated lines (`wc -l` semantics).
  * Declarations: a declaration keyword at the start of a line (after
    optional modifiers) in code with nested block comments, line comments,
    and string literals blanked out.  Comment/string occurrences of e.g.
    `theorem` are therefore NOT counted (the earlier hand count of 364
    for the 10-module subset included two such comment occurrences).
    `definitions` below = def + structure + inductive + abbrev + class +
    instance; the per-keyword breakdown is printed so the aggregate can
    be re-derived.  `example`s are unnamed and counted separately.
  * Substantive / countermodel / elementary: the only honest
    classification on record is the final-repair audit of
    `RecoveredMechanisms.lean` in `../PFPCompressionReview.md`
    (29 substantive + 12 countermodels/refutations + 23 elementary =
    its 64 theorems).  That classification is supplied here as data with
    its provenance and checked to sum to the mechanically counted
    theorem total for that module.  The remaining theorems have no
    classification on record and are reported UNCLASSIFIED; this script
    does not invent one from names or proof shape.
  * Dispositions: counted from `declaration_inventory.tsv`;
    `mechanism_grouping.tsv` is checked to be exactly the UNPORTED rows
    (same multiset of (source_file, decl)); `sorry_draft_ledger.tsv`
    markers are counted by kind and source.
  * Unverified sources: the single remaining fence is
    `lean/pfp/mergedlean.lean` (UNVERIFIED, connector size/display
    limit).  Earlier rate-limit fences for AlephIR / PFP002-PFP021 were
    discharged (see the second-review addendum in the review) and must
    not reappear; `--check` fails if a stale rate-limit claim or a dangling
    `REPORT.md` / `REPORT_C.md` reference is present in the review, the
    runbook, or any reconstructed module.  The canonical report is
    `../PFPCompressionReview.md`.

Usage:
  python3 census.py            # print census.md content to stdout
  python3 census.py --check    # also verify census.md is current, the
                               # review carries the headline numbers,
                               # and no stale fence/reference remains;
                               # exit nonzero on any disagreement
Regenerate the committed output with:
  python3 census.py > census.md
"""

import collections
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
REVIEW = HERE.parent / "PFPCompressionReview.md"
RUNBOOK = HERE / "duplicate_deletion_runbook.md"

DECL_KEYWORDS = [
    "theorem", "lemma", "def", "structure", "inductive",
    "abbrev", "class", "instance", "example", "axiom",
]
DEFINITION_KEYWORDS = ["def", "structure", "inductive", "abbrev", "class", "instance"]

# Supplied classification (provenance: final-repair addendum,
# ../PFPCompressionReview.md, "Vacuous-inflation audit").  Checked below
# against the mechanical theorem count; not derived by this script.
CLASSIFIED = {
    "RecoveredMechanisms.lean": {
        "substantive": 29,
        "countermodels/refutations": 12,
        "elementary/definitional/corollary": 23,
    }
}

UNVERIFIED_SOURCES = [
    "`lean/pfp/mergedlean.lean` — UNVERIFIED (connector size/display "
    "limit); blocks any `pfp/` deletion claim",
]


def strip_comments_and_strings(text):
    """Blank nested /- -/ comments, -- comments, and string literals,
    preserving newlines (so line-start declaration detection is exact)."""
    out = []
    i, depth, n = 0, 0, len(text)
    while i < n:
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif text[i] == '"':
            out.append(" ")
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                else:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
            if i < n:
                out.append(" ")
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def count_module(path):
    text = path.read_text(encoding="utf-8")
    code = strip_comments_and_strings(text)
    counts = {"lines": text.count("\n")}
    for kw in DECL_KEYWORDS:
        counts[kw] = len(re.findall(
            r"(?m)^[ \t]*(?:private\s+|protected\s+|noncomputable\s+|"
            r"partial\s+|unsafe\s+)*" + kw + r"\b", code))
    counts["definitions"] = sum(counts[kw] for kw in DEFINITION_KEYWORDS)
    counts["theorems"] = counts["theorem"] + counts["lemma"]
    counts["sorry_tokens"] = len(re.findall(r"\bsorry\b", code))
    counts["admit_tokens"] = len(re.findall(r"\badmit\b", code))
    return counts


def read_tsv(name):
    lines = (HERE / name).read_text(encoding="utf-8").splitlines()
    header = lines[0].split("\t")
    rows = [line.split("\t") for line in lines[1:] if line]
    return header, rows


def build():
    modules = sorted(HERE.glob("*.lean"))
    per_module = {p.name: count_module(p) for p in modules}
    total = collections.Counter()
    for counts in per_module.values():
        total.update(counts)

    _, inv = read_tsv("declaration_inventory.tsv")
    _, grp = read_tsv("mechanism_grouping.tsv")
    _, ledger = read_tsv("sorry_draft_ledger.tsv")
    dispositions = collections.Counter(r[2] for r in inv)
    grouping = collections.Counter(r[2] for r in grp)
    unported = collections.Counter((r[0], r[1]) for r in inv if r[2] == "UNPORTED")
    grouped = collections.Counter((r[0], r[1]) for r in grp)
    ledger_kinds = collections.Counter(r[2] for r in ledger)

    errors = []
    if sum(dispositions.values()) != len(inv):
        errors.append("disposition counts do not sum to inventory rows")
    if unported != grouped:
        errors.append("mechanism_grouping.tsv is not exactly the UNPORTED rows")
    classified_total = 0
    for name, classes in CLASSIFIED.items():
        s = sum(classes.values())
        classified_total += s
        if s != per_module[name]["theorems"]:
            errors.append(
                f"supplied classification for {name} sums to {s}, "
                f"mechanical theorem count is {per_module[name]['theorems']}")
    if total["axiom"] or total["sorry_tokens"] or total["admit_tokens"]:
        errors.append("axiom/sorry/admit token present in reconstructed code")

    data = {
        "modules": modules, "per_module": per_module, "total": total,
        "inv": inv, "dispositions": dispositions, "grouping": grouping,
        "ledger": ledger, "ledger_kinds": ledger_kinds,
        "classified_total": classified_total, "errors": errors,
    }
    return data


def render(d):
    t = d["total"]
    lines = []
    lines.append("# ANA-051 reconstructed census (mechanically generated)")
    lines.append("")
    lines.append("Generated by `census.py` in this directory; do not hand-edit. "
                 "Regenerate: `python3 census.py > census.md`. "
                 "Verify: `python3 census.py --check`. AuthorityEffect: None.")
    lines.append("")
    lines.append("## Modules")
    lines.append("")
    lines.append("| Module | Physical lines | Definitions | def | structure | "
                 "inductive | abbrev | class | instance | Theorems/lemmas | Examples |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for p in d["modules"]:
        c = d["per_module"][p.name]
        lines.append(
            f"| `{p.name}` | {c['lines']:,} | {c['definitions']:,} | {c['def']} | "
            f"{c['structure']} | {c['inductive']} | {c['abbrev']} | {c['class']} | "
            f"{c['instance']} | {c['theorems']:,} | {c['example']} |")
    lines.append(
        f"| **Total: {len(d['modules'])} modules** | **{t['lines']:,}** | "
        f"**{t['definitions']:,}** | **{t['def']}** | **{t['structure']}** | "
        f"**{t['inductive']}** | **{t['abbrev']}** | **{t['class']}** | "
        f"**{t['instance']}** | **{t['theorems']:,}** | **{t['example']}** |")
    lines.append("")
    lines.append(f"Headline: {len(d['modules'])} modules, {t['lines']:,} physical "
                 f"lines, {t['definitions']:,} definitions "
                 f"(def {t['def']} + structure {t['structure']} + inductive "
                 f"{t['inductive']} + abbrev {t['abbrev']} + class {t['class']} + "
                 f"instance {t['instance']}), {t['theorems']:,} theorem/lemma "
                 f"declarations (theorem {t['theorem']}, lemma {t['lemma']}), "
                 f"{t['example']} examples, {t['axiom']} axiom declarations, "
                 f"{t['sorry_tokens']} `sorry` tokens and {t['admit_tokens']} "
                 f"`admit` tokens in code (comments/strings blanked before counting).")
    lines.append("")
    lines.append("## Theorem classification (supplied, not mechanical)")
    lines.append("")
    for name, classes in CLASSIFIED.items():
        parts = " + ".join(f"{v} {k}" for k, v in classes.items())
        lines.append(f"- `{name}`: {parts} = {sum(classes.values())} theorems "
                     f"(final-repair audit in `../PFPCompressionReview.md`; "
                     f"checked against the mechanical count above).")
    unclassified = t["theorems"] - d["classified_total"]
    lines.append(f"- All other modules: {unclassified:,} theorems UNCLASSIFIED — "
                 f"no substantive/countermodel/elementary classification is on "
                 f"record for them, and none is inferred here from names or "
                 f"proof shape. Examples ({t['example']}) are not theorems and "
                 f"are not classified either.")
    lines.append("")
    lines.append("## Declaration inventory dispositions")
    lines.append("")
    lines.append(f"`declaration_inventory.tsv`: {len(d['inv']):,} attachment "
                 f"declarations, one disposition each.")
    lines.append("")
    lines.append("| Disposition | Count |")
    lines.append("|---|---:|")
    for name in ["UNPORTED", "EXACT_DUPLICATE", "OPEN", "DISTINCT",
                 "PRESERVED", "INVALID"]:
        lines.append(f"| {name} | {d['dispositions'][name]:,} |")
    lines.append(f"| **Total** | **{len(d['inv']):,}** |")
    lines.append("")
    lines.append("Mechanism-level recovery does not change any disposition: "
                 "the UNPORTED count above is the inventory count, and "
                 "`mechanism_grouping.tsv` is exactly those rows.")
    lines.append("")
    lines.append("## UNPORTED grouping (keyword heuristic, not a semantic census)")
    lines.append("")
    lines.append("| Mechanism keyword group | Count |")
    lines.append("|---|---:|")
    for name, count in sorted(d["grouping"].items(), key=lambda kv: -kv[1]):
        lines.append(f"| {name} | {count:,} |")
    lines.append(f"| **Total** | **{sum(d['grouping'].values()):,}** |")
    lines.append("")
    lines.append("## Sorry/DRAFT ledger (source attachments, not reconstructed code)")
    lines.append("")
    lines.append(f"`sorry_draft_ledger.tsv`: {len(d['ledger']):,} rows = "
                 f"{d['ledger_kinds']['sorry_code']:,} code `sorry` + "
                 f"{d['ledger_kinds']['DRAFT_decl']:,} DRAFT declarations.")
    lines.append("")
    lines.append("## Unverified sources")
    lines.append("")
    for src in UNVERIFIED_SOURCES:
        lines.append(f"- {src}.")
    lines.append("- No other source fence remains: the AlephIR and "
                 "PFP002–PFP021 fetches were discharged in the second-review "
                 "addendum of `../PFPCompressionReview.md`.")
    lines.append("")
    return "\n".join(lines)


def check(d, rendered):
    errors = list(d["errors"])
    census_md = HERE / "census.md"
    if not census_md.exists() or census_md.read_text(encoding="utf-8") != rendered:
        errors.append("census.md is missing or stale; regenerate it")
    review = REVIEW.read_text(encoding="utf-8") if REVIEW.exists() else ""
    t = d["total"]
    for needle in [
        f"{len(d['modules'])} modules",
        f"{t['lines']:,} physical lines",
        f"{t['definitions']:,} definitions",
        f"{t['theorems']:,} theorem/lemma",
        f"{d['dispositions']['UNPORTED']:,} UNPORTED",
        "mergedlean.lean",
        "UNVERIFIED",
        "Aleph.TaskBoundReplay",
        "restricted shadow",
    ]:
        if needle not in review:
            errors.append(f"review does not carry {needle!r}")
    # No stale rate-limit fence and no dangling report reference anywhere
    # in the canonical report, the runbook, or the reconstructed modules.
    # (census.py/census.md name the stale tokens only to forbid them.)
    targets = [REVIEW, RUNBOOK] + sorted(HERE.glob("*.lean"))
    for path in targets:
        if not path.exists():
            errors.append(f"missing {path.name}")
            continue
        text = path.read_text(encoding="utf-8")
        if re.search(r"429 hard stop|429 discharged|could not be fetched \(429", text):
            errors.append(f"stale rate-limit claim in {path.name}")
        if re.search(r"REPORT(_C)?\.md", text):
            errors.append(f"dangling REPORT reference in {path.name}")
    return errors


def main(argv):
    d = build()
    rendered = render(d)
    if "--check" in argv:
        errors = check(d, rendered)
        if errors:
            for e in errors:
                print(f"CENSUS CHECK FAILED: {e}", file=sys.stderr)
            return 1
        print("census check: OK "
              f"({len(d['modules'])} modules, {d['total']['lines']:,} lines, "
              f"{d['total']['theorems']:,} theorems, "
              f"{d['dispositions']['UNPORTED']:,} UNPORTED; grouping == "
              f"UNPORTED rows; no stale rate-limit/report reference)")
        return 0
    sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

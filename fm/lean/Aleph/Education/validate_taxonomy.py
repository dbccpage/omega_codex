#!/usr/bin/env python3
"""Validator + derivation rules for M08 taxonomy appendix in the Kimi triage ledger.

Parses ledger rows (table rows with a K-id first cell, plus the 8 grouped
§4 proposal bullets in slice 501-650), parses the appendix TSV code block
between BEGIN/END TAXONOMY TSV markers, and checks:
  * every ledger row id appears exactly once in the appendix (and vice versa)
  * verdict totals preserved: LEGITIMATE 61 / PARTIALLY LEGITIMATE 300 /
    BULLSHIT 51 / UNVERIFIABLE-AS-STATED 218 / PROPOSAL 12 (total 642)
  * dimension values are in the allowed sets
  * appendix rows equal the documented derivation from verdict+notes
    (drift check: editing a verdict/note without regenerating fails)
  * markdown table column-count consistency outside code fences
Prints cross-counts per dimension and ambiguous (undecided) reason classes.
Exit 0 iff all checks pass. AuthorityEffect: None; read-only.
"""
import collections
import re
import sys

import os
LEDGER = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
    os.path.dirname(os.path.abspath(__file__)),
    "Kimi_Aleph_Review_1-650_TRIAGE.md")

VERDICT_RE = re.compile(
    r"^(LEGITIMATE|PARTIALLY(?: LEGITIMATE)?|BULLSHIT|"
    r"UNVERIFIABLE-AS-STATED|PROPOSAL)(†)?( \(as defect\))?$")
EXPECTED = {"LEGITIMATE": 61, "PARTIALLY LEGITIMATE": 300, "BULLSHIT": 51,
            "UNVERIFIABLE-AS-STATED": 218, "PROPOSAL": 12}
ALLOWED = {
    "evidence": {"sourceVerified", "localCopyVerified", "suppliedOnly", "unavailable"},
    "claim": {"correct", "incorrect", "conditional", "undecided"},
    "defect": {"genuine", "alreadyFenced", "noDefect", "undecided"},
    "repair": {"unnecessary", "proposed", "staged", "verified", "open"},
    "reason": {"none", "unverifiableEvidence", "partialMixed",
               "bullshitBasisUnclear", "proposalNotClaim", "scopeNoteVerdict"},
}


def norm_verdict(v):
    v = v.replace("†", "").replace(" (as defect)", "")
    return "PARTIALLY LEGITIMATE" if v == "PARTIALLY" else v


def parse_rows(lines):
    """Return list of dicts: id, slice, verdict, raw verdict, text (all cells)."""
    rows, sl = [], "preamble"
    for i, line in enumerate(lines, 1):
        m = re.match(r"<!-- slice: (\S+) -->", line)
        if m:
            sl = m.group(1)
        if line.startswith("|"):
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if cells and re.fullmatch(r"K[0-9][0-9A-Za-z\-]*", cells[0]):
                vs = [c for c in cells if VERDICT_RE.match(c)]
                assert len(vs) == 1, f"line {i} {cells[0]}: verdict cells {vs}"
                rows.append({"id": cells[0], "slice": sl, "line": i,
                             "verdict": norm_verdict(vs[0]), "raw": vs[0],
                             "text": " | ".join(cells)})
        m = re.match(r"- \*\*(K\d+-[A-Z]\d+)\*\*", line)
        if m and sl == "slice_501-650.md":
            # grouped §4 proposal bullet; include continuation lines
            text = line
            j = i
            while j < len(lines) and lines[j].startswith("  ") and lines[j].strip():
                text += " " + lines[j].strip()
                j += 1
            rows.append({"id": m.group(1), "slice": sl, "line": i,
                         "verdict": "PROPOSAL", "raw": "PROPOSAL", "text": text})
    return rows


# --- Derivation rules (documented in the ledger, M08 section) -------------
FENCED = re.compile(
    r"already (?:self-)?fenced|already scoped|already explicit|header fences|"
    r"headers? (?:already|explicitly)|explicitly fenced|fenced in|self-fenced|"
    r"scopes away|scoped away|disclosed|by design|none claimed|"
    r"already in (?:the )?header|header already|already retained|"
    r"boundary already|already documented|explicit in name|name already scoped|"
    r"already separate|already crosswalked|already gives|already owned|"
    r"explicitly disclaims|prices .* explicitly|deliberately|designed .*not defect|"
    r"scope reminder|scope truism|no .* claim quoted|hypotheses fence|"
    r"explicitly a set|declared .* scope|finite model scope|zero defect|"
    r"already evident|intentionally|not hidden|transparent definition|"
    r"explicit hypothesis|hypothesis explicit|explicitly conditional|"
    r"docstring already|header scopes|already scopes|name/doc.*already", re.I)
GENUINE = re.compile(
    r"genuine|\breal\b|\bgap\b|broader than|overclaim|name.*stronger|"
    r"not (?:stated|proved|derived|connected|linked|enumerated)|"
    r"no .*?(?:theorem|proof|enumeration|manifest|listing|connection|link)|"
    r"missing|absent manifest|duplicat|repetition|obscure|unlinked|"
    r"declared|hardcoded|tautolog|only (?:checks|counts|length|theorem)|"
    r"supplied.*not derived|name broader|doc.*broader|staged|obligation", re.I)
FALSE = re.compile(
    r"\bfalse\b|differs? from|≠|no such|actually|stronger than|backwards|"
    r"refutes|concedes|no defect asserted|not a defect|strawman|"
    r"umbrella|positive result|supplied copy", re.I)
STAGED = re.compile(
    r"\bstaged\b|fixed staged|comment narrowed|boundary note|doc fence staged|"
    r"staged note|staged doc|staged alias|staged theorem|staged fence", re.I)
COMPILE_PASS = re.compile(
    r"compiles PASS|compile PASS|compiled OK|compiles ok|PASS standalone|"
    r"standalone.*PASS", re.I)
NO_FIX = re.compile(
    r"no-fix-needed|no fix needed|no fix;|none — already|none;|none\b.*already|"
    r"not a (?:source )?defect|no-fix", re.I)


def evidence_status(r):
    t, v, sl = r["text"], r["verdict"], r["slice"]
    low = t.lower()
    if v == "UNVERIFIABLE-AS-STATED":
        if re.search(r"no anchor|no target|external|not fetched|body not fetched|"
                     r"missing|absent|owed a target|no .*section|not fetched/checked",
                     low):
            return "unavailable"
        return "suppliedOnly"
    if "†" in r["raw"]:                      # 401-500 provisional rows
        return "suppliedOnly"
    if sl == "slice_501-650.md":
        return "sourceVerified"              # 72 targeted files; U handled above
    if sl == "slice_401-500.md":
        return "sourceVerified"              # the 10 non-† rows
    if sl == "slice_301-400.md":
        return "sourceVerified" if ("FETCHED" in t or "size verified" in low) else "suppliedOnly"
    if sl == "slice_201-300.md":
        return "sourceVerified" if ("VERIFIED" in t or "fetched source" in low) \
            else "suppliedOnly"
    if sl == "slice_101-200.md":
        return "suppliedOnly" if v == "PROPOSAL" else "sourceVerified"
    if sl == "slice_001-100.md":
        if v == "PROPOSAL":
            return "suppliedOnly"
        # evidence base: 6 GitHub fetches + size-matched local copies;
        # line-cited / verified rows rest on the local copies unless the
        # row is purely conditional on an unfetched target.
        if re.search(r"\(l\.\d| l\.\d|verified|header|comment l\.|available source", low):
            return "localCopyVerified"
        return "suppliedOnly"
    return "suppliedOnly"


def repair_status(r, defect):
    t = r["text"]
    if r["verdict"] == "UNVERIFIABLE-AS-STATED":
        return "open"
    if r["verdict"] == "PROPOSAL":
        return "proposed"
    if STAGED.search(t):
        # verified ONLY where the row itself records a compile pass and
        # does not also record compile-unverified (conservative).
        if COMPILE_PASS.search(t) and "compile-unverified" not in t.lower():
            return "verified"
        return "staged"
    if defect in ("alreadyFenced", "noDefect") or NO_FIX.search(t):
        return "unnecessary"
    if re.search(r"proposal|recommendation|rec\.", t, re.I) and \
            r["verdict"] == "PARTIALLY LEGITIMATE":
        return "proposed"
    return "open"


def derive(r):
    """Return (evidence, claim, defect, repair, reason). Verdict untouched."""
    v, t = r["verdict"], r["text"]
    ev = evidence_status(r)
    provisional = "†" in r["raw"] or ev == "suppliedOnly"
    if v == "UNVERIFIABLE-AS-STATED":
        return ev, "undecided", "undecided", "open", "unverifiableEvidence"
    if v == "PROPOSAL":
        return ev, "undecided", "noDefect", "proposed", "proposalNotClaim"
    if v == "LEGITIMATE":
        if re.search(r"not a (?:source )?defect|standing convention|none claimed|"
                     r"zero defect|no claim that .* is tight", t, re.I):
            # true scope sentence, already fenced: verdict kept, dimensions say so
            return ev, "correct", "alreadyFenced", \
                repair_status(r, "alreadyFenced"), "scopeNoteVerdict"
        return ev, "correct", "genuine", repair_status(r, "genuine"), "none"
    if v == "BULLSHIT":
        if "(as defect)" in r["raw"] or FENCED.search(t):
            claim = "conditional" if provisional and "†" in r["raw"] else "correct"
            return ev, claim, "alreadyFenced", "unnecessary", "none"
        if FALSE.search(t):
            claim = "conditional" if "†" in r["raw"] else "incorrect"
            return ev, claim, "noDefect", "unnecessary", "none"
        return ev, "undecided", "undecided", "unnecessary", "bullshitBasisUnclear"
    # PARTIALLY LEGITIMATE: observation sound conditional on quote and/or
    # accurate-but-fenced; split only where the note decides it.
    if re.search(r"not a defect|not an issue|sound recommendation|sound advice",
                 t, re.I):
        claim = "conditional" if provisional else "correct"
        return ev, claim, "noDefect", repair_status(r, "noDefect"), "none"
    fenced, genuine = bool(FENCED.search(t)), bool(GENUINE.search(t))
    if fenced and not genuine:
        claim = "conditional" if provisional else "correct"
        return ev, claim, "alreadyFenced", repair_status(r, "alreadyFenced"), "none"
    if genuine and not fenced:
        claim = "conditional" if provisional else "correct"
        return ev, claim, "genuine", repair_status(r, "genuine"), "none"
    # both signals (mixed) or neither: do not force a defect classification
    return ev, "conditional", "undecided", repair_status(r, "undecided"), "partialMixed"


def parse_appendix(text):
    m = re.search(r"<!-- BEGIN TAXONOMY TSV -->\s*```tsv\n(.*?)```\s*"
                  r"<!-- END TAXONOMY TSV -->", text, re.S)
    assert m, "taxonomy TSV block not found"
    lines = [l for l in m.group(1).splitlines() if l.strip()]
    header = lines[0].split("\t")
    assert header == ["id", "evidence", "claim", "defect", "repair", "reason"], header
    out = {}
    for l in lines[1:]:
        parts = l.split("\t")
        assert len(parts) == 6, f"appendix row not 6 cols: {l!r}"
        assert parts[0] not in out, f"duplicate appendix id {parts[0]}"
        out[parts[0]] = tuple(parts[1:])
    return out


def check_tables(lines):
    """Column-count consistency within each contiguous markdown table."""
    problems, in_fence, table = [], False, []
    def flush(table):
        if len(table) > 1:
            counts = {c for _, c in table}
            if len(counts) > 1:
                problems.append(table)
    for i, line in enumerate(lines, 1):
        if line.startswith("```"):
            in_fence = not in_fence
            flush(table); table = []
            continue
        if in_fence:
            continue
        if line.startswith("|") and line.rstrip().endswith("|"):
            # count unescaped pipes
            n = len(re.findall(r"(?<!\\)\|", line)) - 1
            table.append((i, n))
        else:
            flush(table); table = []
    flush(table)
    return problems


def main():
    text = open(LEDGER).read()
    lines = text.splitlines()
    rows = parse_rows(lines)
    errors = []

    ids = [r["id"] for r in rows]
    if len(ids) != len(set(ids)):
        errors.append(f"duplicate ledger ids: "
                      f"{[k for k, c in collections.Counter(ids).items() if c > 1]}")
    totals = collections.Counter(r["verdict"] for r in rows)
    if dict(totals) != EXPECTED:
        errors.append(f"verdict totals {dict(totals)} != {EXPECTED}")
    if len(rows) != 642:
        errors.append(f"row count {len(rows)} != 642")

    appendix = parse_appendix(text)
    if set(appendix) != set(ids):
        errors.append(f"appendix/ledger id mismatch: "
                      f"missing={sorted(set(ids)-set(appendix))[:10]} "
                      f"extra={sorted(set(appendix)-set(ids))[:10]}")
    for r in rows:
        want = derive(r)
        got = appendix.get(r["id"])
        if got != want:
            errors.append(f"{r['id']}: appendix {got} != derived {want}")
        for name, val in zip(["evidence", "claim", "defect", "repair", "reason"],
                             got or ()):
            if val not in ALLOWED[name]:
                errors.append(f"{r['id']}: {name}={val} not allowed")

    for table in check_tables(lines):
        errors.append(f"table column-count mismatch at lines "
                      f"{table[0][0]}-{table[-1][0]}: {table}")

    # M04 guard: the overclaim must not survive anywhere in the ledger
    if re.search(r"fully source-verified|fully source verified", text, re.I):
        errors.append("M04: 'fully source-verified' still present")

    print(f"rows={len(rows)} verdicts={dict(totals)}")
    for idx, name in enumerate(["evidence", "claim", "defect", "repair", "reason"]):
        print(f"{name}: {dict(sorted(collections.Counter(
            appendix[r['id']][idx] for r in rows).items()))}")
    amb = [r["id"] for r in rows
           if appendix[r["id"]][1] == "undecided" or appendix[r["id"]][2] == "undecided"]
    print(f"ambiguous (claim or defect undecided): {len(amb)}")
    print("reason classes: " + str(dict(sorted(collections.Counter(
        appendix[r['id']][4] for r in rows).items()))))
    u501 = [r["id"] for r in rows if r["slice"] == "slice_501-650.md"
            and r["verdict"] == "UNVERIFIABLE-AS-STATED"]
    print(f"501-650 unverifiable ({len(u501)}): {u501}")
    if errors:
        print("FAIL")
        for e in errors[:40]:
            print(" -", e)
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())

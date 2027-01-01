"""NSE packet handling: two-field YAML generations, typed responses, additive prompt reconstruction.

AuthorityEffect: None. Nothing here admits mathematics; it only parses, records and rebuilds.
"""
from __future__ import annotations

import json
import os
import re
from pathlib import Path

import yaml

SECTIONS = ("a", "w", "o", "r", "op", "ab", "t", "v", "u", "q")
# Fields per row, id included. <r> and <q> are free text.
ARITY = {"a": 3, "w": 4, "o": 4, "op": 8, "ab": 8, "t": 8, "v": 3, "u": 2}
MAX_FIELD, MAX_PAYLOAD, MAX_ROWS = 1500, 6000, 14
ROW_ID = re.compile(r"^\s*([a-z]{1,3}[+.]?\d+(?:\.\d+)?)\s\|\s")
HEADER = re.compile(r"[A-Z]{3,}[A-Z /]*(:| h1)")
LEDGER_ID = re.compile(r"^\s*((?:op|ab)\d{3,}|(?:w|o|a|t|eq|cr|u|v|m)\d{3,}(?:\.c?\d+)?)\s*(?:\||:)", re.M)

HOST_INTERFACE = """\
HOST INTERFACE h1 (additive; earlier meanings unchanged; host executes checks, you never claim to have run them):
  Inside the ten tags, one row per item, fields separated by " | " (space bar space). Evidence and status you write are proposals; the host decides.
  <a>  a1 | local assumption | scope
  <w>  w1 | claim | proof | check ids or none
  <o>  o1 | refuted claim | finite witness | check ids or none
  <op> op1 | signature | scope | prerequisites | construction | receipt: check ids or none | evidence | status
  <ab> ab1 | rejected inference | scope | trigger | countermodel | receipt: check ids or none | evidence | status
       op1, ab1 are temporary; the host assigns the stable ID. To correct an existing row use its existing ID; it is filed as a proposed correction.
  <t>  t1 | source | demand | operation (E R C I L D M T) | target | residual | receipt: check ids or none | evidence
  <v>  v1 | kind | payload
  <u>  u1 | obligation
  <r>, <q> free text. Empty section = none.
  Check kinds:
   fin : one finite structure. {"n":3,"rel":{"R":[[0,1]]},"pred":{"P":[0]},"map":{"f":[1,1,0]},"const":{"c":0},"hold":["all x. not R(x,x)"],"fail":["all x y. (R(x,y) -> R(y,x))"]}
   all : every structure of size 1..n, n<=3, at most 200000 structures. {"n":3,"rel":["R"],"pred":[],"map":[],"hyp":["..."],"goal":"..."}
   lean: Lean 4 core only, no imports. Payload = def/theorem declarations, may span lines. Prelude supplies IsApart (irrefl,symm,cotrans) and IsTight as in Apartness.lean. No sorry, axiom, #commands, macros, attributes, open, native_decide.
   ddc : rational cochain. {"v":["a","b"],"e":[["a","b"]],"f":[[[0,1]]],"x":["1"]}; f lists faces as [edge index, sign]; host computes Phi1, Gamma2.
   Formulas: all x y. / ex x. / not / and / or / -> / <-> / = / != / R(x,y) / P(x) / f(x). Finite checks are classical; they do not decide constructive provability. Only lean does.
  Host policy: admitted = adjudicator accepts + check judged faithful + passing lean (general claim) or passing fin (countermodel). A passing all-check alone stays candidate with its size bound. Otherwise candidate, unresolved or rejected.
"""

HOST_BLOCKS = (
    "LANGUAGE VERSION:",
    "HOST INTERFACE h1",
    "ACQUIRED RESULTS:",
    "LOCAL ASSUMPTIONS:",
    "DDC TAPE:",
    "EQUIVALENCE RECEIPTS:",
    "PROPOSED CORRECTIONS:",
    "UNRESOLVED OBLIGATIONS:",
    "VERIFICATION RECEIPTS:",
    "ROUND METRICS:",
)
_HOST_INTRO = {
    "LANGUAGE VERSION:": "LANGUAGE VERSION: NSE0. No revision licensed. Proposed bindings are filed under PROPOSED CORRECTIONS for human review.",
    "ACQUIRED RESULTS:": "ACQUIRED RESULTS: # id | claim | proof | receipt | evidence | status",
    "LOCAL ASSUMPTIONS:": "LOCAL ASSUMPTIONS: # id | assumption | scope | source",
    "DDC TAPE:": "DDC TAPE: # id | source | demand | operation | target | residual | receipt | evidence",
    "EQUIVALENCE RECEIPTS:": "EQUIVALENCE RECEIPTS: # id | proposed | same as | basis",
    "PROPOSED CORRECTIONS:": "PROPOSED CORRECTIONS: # id | entry | proposal | status; the entry itself is unchanged",
    "UNRESOLVED OBLIGATIONS:": "UNRESOLVED OBLIGATIONS: # id | obligation | source | status",
    "VERIFICATION RECEIPTS:": "VERIFICATION RECEIPTS: # id | JSON, re-executable by verify.py",
    "ROUND METRICS:": "ROUND METRICS: # id | JSON; S=(V,N,C,O,L,B)",
}


class NseError(ValueError):
    """A malformed packet or an unlicensed change, with every problem listed."""

    def __init__(self, problems):
        self.problems = [problems] if isinstance(problems, str) else list(problems)
        super().__init__("; ".join(self.problems))


# --- generations on disk -------------------------------------------------------------

def load(path) -> dict:
    data = yaml.safe_load(Path(path).read_text(encoding="utf-8"))
    return check_packet(data)


def check_packet(data) -> dict:
    if not isinstance(data, dict) or set(data) != {"system_prompt", "user_prompt"}:
        raise NseError("YAML must hold exactly system_prompt and user_prompt")
    if not all(isinstance(v, str) and v.strip() for v in data.values()):
        raise NseError("both fields must be non-empty text")
    return data


def clean(text: str) -> str:
    """Characters a YAML literal block can carry; trailing blanks removed."""
    text = text.replace("\r\n", "\n").replace("\t", "  ")
    text = "".join(c for c in text if c == "\n" or (c.isprintable() and c not in "\u2028\u2029\x85\ufeff"))
    return "\n".join(line.rstrip() for line in text.split("\n")).strip("\n") + "\n"


def dumps(packet: dict) -> str:
    packet = {k: clean(packet[k]) for k in ("system_prompt", "user_prompt")}
    out = ""
    for key, text in packet.items():
        out += f"{key}: |\n" + "".join(("  " + line if line else "") + "\n" for line in text.split("\n")[:-1])
    if yaml.safe_load(out) != packet:
        raise NseError("YAML round trip changed the packet")
    return out


def persist(path, packet: dict) -> Path:
    """Atomic and create-only: an existing generation is never replaced."""
    path = Path(path)
    text = dumps(check_packet(packet))
    tmp = path.with_name(path.name + f".{os.getpid()}.tmp")
    with open(tmp, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
        f.flush()
        os.fsync(f.fileno())
    try:
        os.link(tmp, path)  # fails if the target exists
    except FileExistsError:
        raise NseError(f"{path.name} already exists; generations are never overwritten") from None
    finally:
        tmp.unlink()
    return path


def generation(packet: dict) -> int:
    m = re.match(r"NSE\d+ / ANOMALON / SG(\d+)", packet["system_prompt"])
    if not m:
        raise NseError("system_prompt does not start with its generation header")
    return int(m.group(1))


# --- typed responses -------------------------------------------------------------------

def ids_in(field: str) -> list[str]:
    return re.findall(r"\bv\d+\b", field)


def parse_response(text: str) -> dict:
    """Sections and typed rows, or NseError naming every defect found."""
    bad, sections = [], {}
    for tag in SECTIONS:
        found = re.findall(rf"^[ \t]*<{tag}>(.*?)</{tag}>[ \t]*$", text, re.S | re.M)
        if len(found) != 1:
            bad.append(f"section <{tag}> must appear exactly once, start its own line and be closed (found {len(found)})")
        else:
            sections[tag] = clean(found[0]).strip("\n")
    if bad:
        raise NseError(bad)
    out = {"r": sections["r"].strip(), "q": sections["q"].strip()}
    for tag, arity in ARITY.items():
        out[tag] = _rows(tag, sections[tag], arity, bad)
    if not any(out[t] for t in ("w", "o", "op", "ab", "u")):
        bad.append("no result, countermodel, operad, antibody or obligation row: the delta is empty")
    if out["q"].lower() in ("", "none"):
        bad.append("<q> must state the next demand")
    for key in ("r", "q"):
        if len(out[key]) > 3 * MAX_FIELD:
            bad.append(f"<{key}> is longer than {3 * MAX_FIELD} characters")
    checks = {r[0] for r in out["v"]}
    for tag in ("w", "o", "op", "ab", "t"):
        col = {"w": 3, "o": 3, "op": 5, "ab": 5, "t": 6}[tag]
        for row in out[tag]:
            for ref in ids_in(row[col]):
                if ref not in checks:
                    bad.append(f"{row[0]} cites check {ref}, which <v> does not define")
    for row in out["v"]:
        if row[1] not in ("fin", "all", "lean", "ddc"):
            bad.append(f"{row[0]}: unknown check kind {row[1]!r}")
    if bad:
        raise NseError(bad)
    return out


def _rows(tag, body, arity, bad):
    if body.strip().lower() in ("", "none", "none."):
        return []
    chunks = []
    for line in body.split("\n"):
        if ROW_ID.match(line):
            chunks.append(line.strip())
        elif chunks:
            chunks[-1] += "\n" + line
        elif line.strip():
            bad.append(f"<{tag}> has text before its first row: {line.strip()[:60]!r}")
            return []
    rows, seen = [], set()
    shape = next(l.split(">", 1)[1].strip() for l in HOST_INTERFACE.split("\n") if l.startswith(f"  <{tag}>")) if tag != "v" else "v1 | kind | payload"
    for chunk in chunks:
        parts = [p.strip() for p in chunk.split(" | ", arity - 1)] if tag == "v" else \
                [" ".join(p.split()) for p in re.split(r"\s\|\s", chunk)]
        if tag == "v" and len(parts) == 3:
            parts[2] = re.sub(r"^```\w*\n|\n?```$", "", chunk.split(" | ", 2)[2].strip("\n ")).rstrip()
        if tag == "u" and len(parts) > arity:
            parts = [parts[0], "; ".join(parts[1:])]
        if len(parts) != arity:
            bad.append(f"<{tag}> row {parts[0]!r} has {len(parts)} fields, needs {arity}: {shape}")
            continue
        if not re.fullmatch(rf"{tag}\d+(?:\.\d+)?", parts[0]):
            bad.append(f"<{tag}> row id {parts[0]!r} must start with {tag}")
        if parts[0] in seen:
            bad.append(f"duplicate row id {parts[0]}")
        if any(not p for p in parts):
            bad.append(f"{parts[0]} has an empty field; write none")
        if any(len(p) > (MAX_PAYLOAD if tag == "v" else MAX_FIELD) for p in parts):
            bad.append(f"{parts[0]} has a field over the length limit")
        seen.add(parts[0])
        rows.append(parts)
    if len(rows) > MAX_ROWS:
        bad.append(f"<{tag}> has {len(rows)} rows, limit {MAX_ROWS}")
    return rows


# --- reconstruction -------------------------------------------------------------------

def host_ready(system: str) -> bool:
    return all(re.search("^" + re.escape(b), system, re.M) for b in HOST_BLOCKS)


def add_host_blocks(packet: dict) -> dict:
    """The one-time additive step from a supplied seed: no seed line or demand changes."""
    system = clean(packet["system_prompt"])
    for block in HOST_BLOCKS:
        if not re.search("^" + re.escape(block), system, re.M):
            system += "\n" + (HOST_INTERFACE if block.startswith("HOST") else _HOST_INTRO[block] + "\n")
    new = {"system_prompt": system, "user_prompt": clean(packet["user_prompt"])}
    guard(packet["system_prompt"], system, header=False)
    return new


def append_rows(system: str, header: str, rows: list[str]) -> str:
    """Add indented rows at the end of the block opened by ``header``."""
    if not rows:
        return system
    lines = system.split("\n")
    start = next((i for i, l in enumerate(lines) if l.startswith(header)), None)
    if start is None:
        raise NseError(f"section {header!r} is missing")
    end = start + 1
    while end < len(lines) and not HEADER.match(lines[end]):
        end += 1
    while end > start + 1 and not lines[end - 1].strip():
        end -= 1
    flat = ["  " + " ".join(r.split("\n")) for r in rows]
    return "\n".join(lines[:end] + flat + lines[end:])


def guard(old: str, new: str, header: bool = True) -> None:
    """Refuse any deletion, edit or reordering of earlier lines except the two header lines."""
    lines = [l for l in clean(old).split("\n") if l.strip()]
    if header:
        lines = lines[2:]
    rest = iter(clean(new).split("\n"))
    for line in lines:
        if not any(line == candidate for candidate in rest):
            raise NseError(f"UNLICENSED_CHANGE: earlier line lost or moved: {line[:90]!r}")


def ledger_ids(system: str) -> list[str]:
    return LEDGER_ID.findall(system)


def block_rows(system: str, header: str) -> list[list[str]]:
    lines, out, on = system.split("\n"), [], False
    for line in lines:
        if line.startswith(header):
            on = True
        elif on and HEADER.match(line):
            break
        elif on and " | " in line:
            out.append([p.strip() for p in line.strip().split(" | ", 1)])
    return out


def row_status(system: str) -> dict[str, str]:
    """Status of each historical claim row, never edited in place."""
    out = {}
    for line in system.split("\n"):
        parts = line.strip().split(" | ")
        if len(parts) >= 6 and re.fullmatch(r"(op|ab)\d{3,}|[wo]\d{3,}\.\d+", parts[0]):
            out[parts[0]] = parts[-1].split(":")[0]
    return out


def acquired(system: str, gen: int) -> int:
    """Distinct passing receipt digests first seen in gen behind admitted rows.

    This counts formal checks, not the number of semantically distinct facts.
    """
    sha = {rid: r["sha256"] for rid, r in json_rows(system, "VERIFICATION RECEIPTS:") if r["result"] == "pass"}
    tag = f"v{gen:03d}."
    before = {digest for rid, digest in sha.items() if int(rid[1:].split(".")[0]) < gen}
    cited = set()
    for line in system.split("\n"):
        parts = line.strip().split(" | ")
        if len(parts) >= 6 and parts[-1] == "admitted":
            cited |= {sha[r] for r in parts[-3].split(",") if r.startswith(tag) and r in sha}
    return len(cited - before)


def json_rows(system: str, header: str) -> list[tuple[str, dict]]:
    return [(rid, json.loads(body)) for rid, body in block_rows(system, header)]


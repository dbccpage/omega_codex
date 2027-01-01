"""NSE packet handling: two-field YAML generations, typed responses, additive prompt reconstruction.

AuthorityEffect: None. Nothing here admits mathematics; it only parses, records and rebuilds.
"""
from __future__ import annotations

import json
import os
import re
from pathlib import Path

import yaml

MAX_FIELD, MAX_PAYLOAD, MAX_MOVES, MAX_CHECKS = 1500, 6000, 24, 20
CHECK_KINDS = ("fin", "all", "lean", "ddc")
# move -> (row kind, required fields, optional fields), in the order of the stored row
MOVES = {
    "prove": ("w", ("claim", "proof"), ()),
    "settle": ("w", ("claim", "proof"), ()),
    "refute": ("o", ("claim", "witness"), ()),
    "operad": ("op", ("signature", "construction"), ("scope", "prerequisites")),
    "antibody": ("ab", ("rejected", "countermodel"), ("scope", "trigger")),
    "assume": ("a", ("assumption",), ("scope",)),
    "open": ("u", ("obligation",), ()),
    "ddc": ("t", ("letter", "source", "target"), ("residual",)),
    "correct": ("cr", ("target", "proposal"), ()),
}
HEADER = re.compile(r"[A-Z]{3,}[A-Z /]*(:| h\d)")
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

MOVE_INTERFACE = """\
HOST INTERFACE h2 (additive). It replaces only the reply envelope: no tags, no row ids, no check ids. Section meanings, check kinds, formulas and host policy stay as in h1.
  Reply with one JSON object and nothing else: {"moves":[MOVE, MOVE, ...]}. At most 24 moves. You propose moves; the host plays them.
  Each move carries its own evidence in "checks", a list of {"kind":"fin|all|lean|ddc","payload":...}. Payload is an object for fin, all, ddc and one string with \\n line breaks for lean. Use [] when you have none.
  A move the host cannot play is refused alone, with a code, and changes nothing. The other moves still count.
   {"op":"prove","claim":"...","proof":"...","checks":[...]}                    a result (w)
   {"op":"settle","target":"w008.2","claim":"...","proof":"...","checks":[...]}  closes an OPEN TARGET or gives an unreceipted ledger entry its first receipt; needs a passing lean check, or fin for a countermodel
   {"op":"refute","claim":"...","witness":"...","checks":[...]}                 a countermodel (o)
   {"op":"operad","signature":"...","scope":"...","prerequisites":"...","construction":"...","checks":[...]}
   {"op":"antibody","rejected":"...","scope":"...","trigger":"...","countermodel":"...","checks":[...]}
   {"op":"assume","assumption":"...","scope":"..."}                            a local assumption (a)
   {"op":"open","obligation":"..."}                                            an obligation you could not meet (u)
   {"op":"ddc","letter":"E","source":"...","target":"...","residual":"...","checks":[...]}
   {"op":"correct","target":"op005","proposal":"..."}                          filed for human review; the entry does not change
  Changing, deleting or promoting an existing entry is not a move.
  Lean payload example: "theorem ex (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩". A failed or missing check leaves a claim open; it refutes nothing.
  To show that report f cannot determine demand g, one fin structure with hold ["ex x y. (f(x) = f(y) and g(x) != g(y))"] is enough.
"""
REPLY_LINE = 'REPLY: one JSON object {"moves":[...]} under HOST INTERFACE h2. It replaces the ten tags.'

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
    "HOST INTERFACE h2",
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


# --- typed moves --------------------------------------------------------------------------

def ids_in(field: str) -> list[str]:
    return re.findall(r"\bv\d+\b", field)


def parse_moves(text: str, system: str) -> dict:
    """Play each proposed move onto typed rows. A refused move is recorded by code and changes nothing else.

    NseError only when there is no readable object or no move survives: then there is no reply to judge.
    """
    body = text[text.find("{"):text.rfind("}") + 1]
    try:
        data = json.loads(body, strict=False)
    except ValueError as e:
        raise NseError(f"the reply is not one JSON object: {e}") from None
    if not isinstance(data, dict) or not isinstance(data.get("moves"), list):
        raise NseError('the reply must be {"moves": [...]}')
    out = {k: [] for k in ("a", "w", "o", "op", "ab", "t", "v", "u", "cr", "refused")}
    out["targets"], targets, checks = {}, entry_ids(system), {}
    for n, move in enumerate(data["moves"], 1):
        code = "LIMIT_REACHED" if n > MAX_MOVES else _play(move, out, targets, checks)
        if code:
            op = move.get("op") if isinstance(move, dict) else None
            out["refused"].append({"move": n, "op": op if op in list(MOVES) else "unknown", "code": code})
    if not any(out[k] for k in ("w", "o", "op", "ab", "u")):
        raise NseError(["no playable result, countermodel, operad, antibody or obligation move"]
                       + [f"move {r['move']} ({r['op']}): {r['code']}" for r in out["refused"]])
    return out


def _play(move, out, targets, checks) -> str | None:
    """Add one move to ``out``, or return its refusal code with ``out`` untouched."""
    if not isinstance(move, dict) or not isinstance(move.get("op"), str) or move["op"] not in MOVES:
        return "UNKNOWN_MOVE"
    op = move["op"]
    kind, required, optional = MOVES[op]
    field = {}
    for key in (*required, *optional, *(("target",) if op == "settle" else ())):
        value = move.get(key)
        value = " ".join(clean(value).split()).replace(" | ", " / ") if isinstance(value, str) else ""
        if not value and key not in optional:
            return f"MISSING_FIELD {key}"
        if len(value) > MAX_FIELD:
            return f"FIELD_TOO_LONG {key}"
        field[key] = value or "not stated"
    if op in ("settle", "correct") and field["target"] not in targets:
        return "TARGET_NOT_FOUND"
    given, new = move.get("checks") or [], {}
    if not isinstance(given, list):
        return "CHECKS_NOT_A_LIST"
    refs = []
    for c in given:
        if not isinstance(c, dict) or c.get("kind") not in CHECK_KINDS:
            return "UNKNOWN_CHECK_KIND"
        payload = c.get("payload")
        if isinstance(payload, dict) and c["kind"] != "lean":
            payload = json.dumps(payload, ensure_ascii=False)
        if not isinstance(payload, str) or not payload.strip():
            return "PAYLOAD_MISSING"
        payload = clean(payload).strip("\n")
        if len(payload) > MAX_PAYLOAD:
            return "PAYLOAD_TOO_LONG"
        key = (c["kind"], payload)
        if key not in checks and key not in new:
            if len(checks) + len(new) == MAX_CHECKS:
                return "TOO_MANY_CHECKS"
            new[key] = f"v{len(checks) + len(new) + 1}"
        refs.append(checks.get(key) or new[key])
    checks.update(new)
    out["v"] += [[vid, k, payload] for (k, payload), vid in new.items()]
    row, ref = [f"{kind}{len(out[kind]) + 1}"], ",".join(dict.fromkeys(refs)) or "none"
    if kind in ("w", "o"):
        row += [field[required[0]], field[required[1]], ref]
    elif kind in ("op", "ab"):
        row += [field[required[0]], field[optional[0]], field[optional[1]], field[required[1]], ref, "F0", "candidate"]
    elif kind == "t":
        row += [field["source"], "", field["letter"], field["target"], field["residual"], ref, "F0"]
    else:
        row += [field[k] for k in (*required, *optional)]
    out[kind].append(row)
    if op == "settle":
        out["targets"][row[0]] = field["target"]
    return None


# --- reconstruction -------------------------------------------------------------------

def host_ready(system: str, moves: bool = True) -> bool:
    """Whether the host blocks are present. Generations written before h2 lack only that one."""
    return all(re.search("^" + re.escape(b), system, re.M) for b in HOST_BLOCKS if moves or b != "HOST INTERFACE h2")


def add_host_blocks(packet: dict, moves: bool = True) -> dict:
    """The one-time additive step from a supplied seed: no seed line or demand changes."""
    system = clean(packet["system_prompt"])
    for block in (b for b in HOST_BLOCKS if moves or b != "HOST INTERFACE h2"):
        if not re.search("^" + re.escape(block), system, re.M):
            text = {"HOST INTERFACE h1": HOST_INTERFACE, "HOST INTERFACE h2": MOVE_INTERFACE}.get(block)
            system += "\n" + (text or _HOST_INTRO[block] + "\n")
    user = clean(packet["user_prompt"])
    new = {"system_prompt": system, "user_prompt": user if REPLY_LINE in user or not moves else user + REPLY_LINE + "\n"}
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


def entry_ids(system: str) -> set[str]:
    """Every id a move may name: operads, antibodies, results, countermodels and obligations."""
    return {i for i in ledger_ids(system) if re.match(r"(op|ab|w|o|u)\d", i)}


def settled(system: str) -> set[str]:
    return {m.group(1) for _, body in block_rows(system, "EQUIVALENCE RECEIPTS:")
            if (m := re.match(r"\S+ \| (\S+) \| \S+ settles it", body))}


def open_targets(system: str) -> list[str]:
    """What is still owed: candidate and unresolved rows, then obligations, less everything settled."""
    done = settled(system)
    rows = [i for i, s in row_status(system).items() if s in ("candidate", "unresolved")]
    return [i for i in rows + [i for i, _ in block_rows(system, "UNRESOLVED OBLIGATIONS:")] if i not in done]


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


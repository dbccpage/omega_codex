"""Separate the Lean type, the unproved aggregate, and the one next operation.

The note and the saved residual are concatenations of three fields. The checker
fails when those fields share a sentence or when seq 7's witness is not the
next-operation file.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEMMA = HERE / "lemma_sig.txt"
UNPROVED = HERE / "unproved_line.txt"
NEXT = HERE / "next_op.txt"
NOTE = HERE / "RESIDUE_SQUARE.md"
TRACE = HERE / "residue_square_ddc_trace.jsonl"
PROPOSAL = HERE / "residue_square_proposal.json"
LEAN = HERE / "HigherPowerMajorant.lean"

STOP = """\
`GRH.DiagonalBudget.diagonal_fits` is the integer inequality `(x * (log₂ x) ^ 2) ^ k ≤ ((4 * k) ^ 2) ^ k * x ^ (k + 2)`. It does not state `∑_{p ≤ x} (log p) ^ 2`.

`GRH.ResidueCocycle.linear_pair_against_prime_support` is the equal-report pair: `d₂` of `A(m, n) = n - m` on `(0, 5, 6)` is `0`, the step at `5` is `1`, and `6` is not a prime power.

`GRH.AggregateLiftBudget.same_demand_different_presentation` compares presentation cost. `charge 1 1 0 [4]` equals `charge 1 1 0 [3, 1]`. This comparison does not locate a zero.

The distinct-prime same-class sum is a later cancellation. This argument stops before a theorem of the boxed square-sum, and before a theorem that every Dirichlet zero in the open strip has real part `1/2`. `CLAIM-RH` stays open.\
"""


def read_text(path: Path) -> str:
    data = path.read_bytes()
    if data.startswith(b"\xef\xbb\xbf"):
        raise SystemExit(f"{path.name} has a UTF-8 BOM")
    return data.decode("utf-8")


def render(lemma: str, unproved: str, next_op: str) -> str:
    def body(text: str) -> str:
        return text.strip("\n")

    parts = [
        "# Residue-class square: where the argument stops",
        "",
        "## Strongest proved lemmas",
        "",
        body(lemma),
        "",
        "## First unproved line",
        "",
        body(unproved),
        "",
        "## One next operation",
        "",
        body(next_op),
        "",
        "## Stop line",
        "",
        STOP,
        "",
    ]
    return "\n".join(parts)


def extract_lemma_sig(log: str) -> str:
    log = log.replace("\r\n", "\n").replace("\r", "\n")
    blocks: list[str] = []
    rest = log
    while "LEMMA_SIG_BEGIN" in rest:
        _, _, rest = rest.partition("LEMMA_SIG_BEGIN")
        body, found, rest = rest.partition("LEMMA_SIG_END")
        if not found:
            raise SystemExit("LEMMA_SIG_BEGIN without LEMMA_SIG_END")
        blocks.append(body.strip("\n"))
    if len(blocks) < 2:
        raise SystemExit(f"expected two LEMMA_SIG blocks, found {len(blocks)}")
    if any(block != blocks[0] for block in blocks):
        raise SystemExit("LEMMA_SIG blocks from the two Lean runs disagree")
    if blocks[0] == "":
        raise SystemExit("LEMMA_SIG block is empty")
    return blocks[0] + "\n"


def character_quantifier(text: str) -> bool:
    if "χ" in text or "Dirichlet" in text:
        return True
    words = text.replace("`", " ").replace("_", " ").split()
    return "character" in words


def discharged_as_success(text: str) -> bool:
    cursor = 0
    while True:
        at = text.find("discharged", cursor)
        if at < 0:
            return False
        prefix = text[max(0, at - 4) : at]
        if prefix != "not ":
            return True
        cursor = at + len("discharged")


def row_hash(row: dict) -> str:
    hasher = hashlib.sha256()
    hasher.update(int(row["seq"]).to_bytes(8, "little"))
    hasher.update(row["letter"].encode())
    hasher.update(row["actor"].encode())
    hasher.update(row["before_state"].encode())
    hasher.update(row["after_state"].encode())
    hasher.update(row["witness"].encode())
    if row.get("refusal_reason"):
        hasher.update(b":refusal:")
        hasher.update(row["refusal_reason"].encode())
    if row.get("prev_step_hash"):
        hasher.update(b":prev:")
        hasher.update(row["prev_step_hash"].encode())
    return hasher.hexdigest()


def fail(message: str) -> None:
    print(f"FAIL {message}")
    raise SystemExit(1)


def check(residual: Path, lean_log: Path) -> None:
    lemma = read_text(LEMMA)
    unproved = read_text(UNPROVED)
    next_op = read_text(NEXT)
    note = read_text(NOTE)
    saved = read_text(residual)
    expected = render(lemma, unproved, next_op)
    dumped = extract_lemma_sig(read_text(lean_log))

    if lemma != dumped:
        fail("lemma_sig.txt is not the Lean #check dump")
    if "√" in lemma or character_quantifier(lemma):
        fail("lemma_sig.txt contains a real radical or a character quantifier")
    for name in (
        "per_prime_at_most_log",
        "prime_slots",
        "higher_power_majorant",
        "floor_le_sqrt",
    ):
        if name not in lemma:
            fail(f"lemma_sig.txt does not name {name}")
    for banned in ("hchar", "floor_le_sqrt", "sqrtLog", "Law", "assumes"):
        if banned in unproved:
            fail(f"unproved_line.txt contains {banned}")
    if "√x log x" not in unproved or "χ" not in unproved:
        fail("unproved_line.txt dropped the aggregate inequality")
    if "m log p" not in next_op or "|χ|" not in next_op:
        fail("next_op.txt dropped the per-prime operation")
    for banned in ("floor_le_sqrt", "sqrtLog"):
        if banned in next_op:
            fail(f"next_op.txt contains {banned}")
    if discharged_as_success(next_op):
        fail("next_op.txt marks the analytic step discharged")
    if "not discharged" not in next_op:
        fail("next_op.txt does not keep the analytic step refused")
    if note != expected:
        fail("RESIDUE_SQUARE.md is not the concatenation of the three fields")
    if saved != expected:
        fail("residual is not the concatenation of the three fields")
    if "assumes that bound" in note or "assumes that bound" in saved:
        fail("the hchar aggregate identification is still in the note")
    lean_src = read_text(LEAN)
    if "assumes that bound" in lean_src or "χ" in lean_src or "√" in lean_src:
        fail("HigherPowerMajorant.lean still glues hchar to the aggregate")

    rows = [json.loads(line) for line in read_text(TRACE).splitlines() if line]
    letters = "".join(row["letter"] for row in rows)
    if "E" in letters:
        fail(f"trace marks a step discharged: {letters}")
    prev = None
    for row in rows:
        if row_hash(row) != row["step_hash"]:
            fail(f"seq {row['seq']} step_hash does not match its fields")
        if row["prev_step_hash"] != prev:
            fail(f"seq {row['seq']} prev_step_hash breaks the chain")
        prev = row["step_hash"]
    if letters != "CMCIMDR":
        fail(f"trace letters are {letters}")
    seq2 = rows[1]
    if seq2["letter"] != "M" or seq2["refusal_reason"] != "REFUSED_DETECTOR_INADEQUATE":
        fail("seq 2 is not the refused analytic repair")
    seq7 = rows[6]
    if seq7["letter"] != "R":
        fail("seq 7 is not a residual projection")
    if seq7["witness"] != next_op:
        fail("seq 7 witness is not the exact bytes of next_op.txt")
    proposal = json.loads(read_text(PROPOSAL))
    detail = proposal["dda_candidate"]["defect_traces"][0]["steps"][0]["detail"]
    if "hchar" in detail or "floor_le_sqrt" in detail or discharged_as_success(detail):
        fail("proposal detail identifies hchar with the aggregate or discharges the step")
    if "m log p" not in detail or "|χ|" not in detail or "not discharged" not in detail:
        fail("proposal detail dropped the refused per-prime operation")
    if proposal["dda_candidate"]["defect_traces"][0]["steps"][0]["op"] != "R":
        fail("proposal operation is not R")
    print("separation_ok")
    print(f"letters={letters}")
    print("seq2=M REFUSED_DETECTOR_INADEQUATE")
    print("seq7=R witness=next_op.txt")
    print("note=concatenation")
    print("residual=concatenation")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--residual", type=Path, required=True)
    parser.add_argument("--lean-log", type=Path, required=True)
    parser.add_argument("--render", action="store_true")
    args = parser.parse_args()
    if args.render:
        dumped = extract_lemma_sig(read_text(args.lean_log))
        LEMMA.write_bytes(dumped.encode("utf-8"))
        text = render(read_text(LEMMA), read_text(UNPROVED), read_text(NEXT))
        NOTE.write_bytes(text.encode("utf-8"))
        args.residual.write_bytes(text.encode("utf-8"))
    check(args.residual, args.lean_log)


if __name__ == "__main__":
    try:
        main()
    except BrokenPipeError:
        sys.exit(1)
